#!/usr/bin/env python3
"""Stack code for the verifier's programs, found with `gsr schedule`.

`GROTH16_LISTINGS=1 cargo test schedules_are_current` writes each program of the script as
`schedules/<name>.txt`, in the format `gsr schedule` reads. This tool writes the stack code for it to
`schedules/<name>.asm`, which the script reads back; it checks the code with `gsr schedule --verify`, and so does
`cargo test`.

    tools/schedule.py search NAME ... [--seconds S]   improve the named programs' schedules

`gsr schedule` searches one program of up to about fifteen operations well. The programs here have up to 161, so
the search improves a schedule a window at a time: between two cuts the stacks are fixed, and the code between
them is a program of its own. Before it goes to `gsr schedule`,

* the bottom of the stack that the window leaves in place is taken off, and each read of it becomes an operation
  without operands, a 2-byte push the search may repeat, which is turned into `<depth> OP_PICK` afterwards;
* every constant becomes a short number, so that a `<p> OP_MOD` costs the search 2 bytes and not 34.

A window's new code replaces the old if its stack moves cost less: varops, the unrolling charge of 300 per
instruction and the write cost of its bytes, with each byte also worth 10,000 / runs varops of weight. The start
is the schedule in `schedules/`, or one that fetches every operand with `OP_PICK` or `OP_ROLL`.

Programs that compute the same share code, so that `gsr compress` shares it too:
* the three pairs of a walk step: pair 0 is searched, and pairs 1 and 2 read their own block instead;
* a chord step ends with the tangent step's code: `add_plus0` is searched up to where `double0`'s code has only
  operations of `add_plus0` left, and goes on with that code;
* `add_minus` runs `add_plus`'s code, with `y + qy` where `add_plus` has `y + p - qy`.
"""
import concurrent.futures as cf
import os, random, re, subprocess, sys, time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
DIR = os.path.join(ROOT, 'schedules')
GSR = os.environ.get('GSR', 'gsr')
PAIRS = ('double', 'add_plus', 'add_minus')
BLOCK = 7  # read-only items of a pair, below which the pair programs start at 2

BINARY = {'ADD', 'SUB', 'MUL', 'MOD'}
UNARY = {'2MUL'}
COMMUTE = {'ADD', 'MUL'}
MOVES = {  # (taken, left) by position from the top, for the opcodes that copy or move items
    'DUP': (1, [0, 0]), 'OVER': (2, [1, 0, 1]), '2DUP': (2, [1, 0, 1, 0]), '3DUP': (3, [2, 1, 0, 2, 1, 0]),
    '2OVER': (4, [3, 2, 1, 0, 3, 2]), 'TUCK': (2, [0, 1, 0]), 'SWAP': (2, [0, 1]), 'ROT': (3, [1, 0, 2]),
    '2SWAP': (4, [1, 0, 3, 2]), '2ROT': (6, [3, 2, 1, 0, 5, 4]), 'DROP': (1, []), '2DROP': (2, []),
    'NIP': (2, [0]),
}
SHORT = {('pick', 0): 'DUP', ('pick', 1): 'OVER', ('roll', 1): 'SWAP', ('roll', 2): 'ROT'}


# ---------------------------------------------------------------------------
# Programs and scripts.

class Listing:
    """A program as the listing writes it: inputs, outputs, and operations `results = operands : code`."""

    def __init__(self, name):
        self.name = name
        text = open(os.path.join(DIR, name + '.txt')).read()
        lines = [l.split('#')[0].strip() for l in text.split('\n')]
        self.runs = int(re.search(r'run (\d+) times', text).group(1))
        lines = [l for l in lines if l]
        self.ins = lines[0].split()[1:]
        self.outs = lines[1].split()[1:]
        self.ops = []
        for line in lines[2:]:
            res, rest = line.split('=', 1)
            operands, code = rest.split(':', 1)
            self.ops.append((res.split(), operands.split(), code.split()))


def canonical(toks):
    """The one-byte opcode for each copy or move that has one, and no `0 OP_ROLL`."""
    return [('op', SHORT[t]) if t in SHORT else t for t in toks if t != ('roll', 0)]


def words(toks):
    """Tokens as text, as `gsr schedule --asm` writes them."""
    return ' '.join(f'{v} {k.upper()}' if k in ('pick', 'roll') else v for k, v in canonical(toks))


def tokens(text):
    """Text as tokens: ('push', word), ('op', name), ('pick', depth) or ('roll', depth)."""
    out, ws, i = [], text.split(), 0
    while i < len(ws):
        if ws[i].isdigit() and ws[i + 1:i + 2] in (['PICK'], ['ROLL']):
            out.append((ws[i + 1].lower(), int(ws[i])))
            i += 2
        else:
            out.append(('push' if ws[i].isdigit() or ws[i].startswith('0x') else 'op', ws[i]))
            i += 1
    return canonical(out)


class Values:
    """Values as terms: an input, a constant or an opcode applied to values (operands sorted where they commute)."""

    def __init__(self, names):
        self.ids, self.key, self.size = {}, [], []
        self.ins = [self.intern(('in', n), 32) for n in names]

    def intern(self, key, size):
        if key not in self.ids:
            self.ids[key] = len(self.key)
            self.key.append(key)
            self.size.append(size)
        return self.ids[key]

    def const(self, w):
        size = (len(w) - 2) // 2 if w.startswith('0x') else 1
        return self.intern(('const', w), size)

    def is_const(self, v):
        return self.key[v][0] == 'const'

    def apply(self, op, args):
        s = [self.size[a] for a in args]
        size = {'ADD': lambda: max(s) + 1, 'SUB': lambda: s[0], 'MUL': lambda: s[0] + s[1],
                'MOD': lambda: min(s), '2MUL': lambda: s[0] + 1}[op]()
        return self.intern((op,) + tuple(sorted(args) if op in COMMUTE else args), size)

    def step(self, st, alt, t):
        k, v = t
        if k == 'push':
            st.append(self.const(v))
        elif k == 'pick':
            st.append(st[-1 - v])
        elif k == 'roll':
            st.append(st.pop(-1 - v))
        elif v in BINARY:
            b, a = st.pop(), st.pop()
            st.append(self.apply(v, (a, b)))
        elif v in UNARY:
            st.append(self.apply(v, (st.pop(),)))
        elif v == 'TOALTSTACK':
            alt.append(st.pop())
        elif v == 'FROMALTSTACK':
            st.append(alt.pop())
        else:
            n, left = MOVES[v]
            top = st[len(st) - n:]
            del st[len(st) - n:]
            st.extend(top[n - 1 - d] for d in left)

    def run(self, toks, st, alt=()):
        st, alt = list(st), list(alt)
        states = [(tuple(st), tuple(alt))]
        for t in toks:
            self.step(st, alt, t)
            states.append((tuple(st), tuple(alt)))
        return states


def write_cost(n):
    return 800 + 7 * ((n + 7) // 8 * 8)


def cost(values, toks, st, alt, per_byte):
    """What the stack moves cost in varops: BIP 440's charges at 0xC2, 300 per instruction for unrolling and the
    write cost of its bytes, plus `per_byte` per byte of script. The other opcodes are the same in every schedule."""
    st, alt, c = list(st), list(alt), 0.0
    for t in toks:
        k, v = t
        size = lambda d: values.size[st[-1 - d]]
        if k in ('pick', 'roll'):
            n, b = 2, 2 if v <= 16 else 3
            push = 300 + 800 + 56
            e = push + 300 + 366 + (write_cost(size(v)) if k == 'pick' else 200 + 23 * (v + 1))
        elif k == 'push' or v in BINARY or v in UNARY:
            n = b = e = 0
        else:
            n = b = 1
            moved = {'TUCK': 2, 'SWAP': 2, 'ROT': 3, '2SWAP': 4, '2ROT': 6, 'NIP': 2,
                     'TOALTSTACK': 1, 'FROMALTSTACK': 1}
            copied = {'DUP': [0], 'OVER': [1], '2DUP': [1, 0], '3DUP': [2, 1, 0], '2OVER': [3, 2], 'TUCK': [0]}
            e = 300 + sum(write_cost(size(d)) for d in copied.get(v, [])) + (200 + 23 * moved[v] if v in moved else 0)
        c += e + 300 * n + (7 + per_byte) * b
        values.step(st, alt, t)
    return c


def plain(listing):
    """The schedule that runs the operations as listed, fetching every operand with a copy or a move."""
    left = {}
    for _, operands, _ in listing.ops:
        for x in operands:
            left[x] = left.get(x, 0) + 1
    for x in listing.outs:
        left[x] = left.get(x, 0) + 1
    st, toks = list(listing.ins), []

    def fetch(x, placed):
        depth = len(st) - 1 - max(i for i in range(len(st) - placed) if st[i] == x)
        left[x] -= 1
        toks.append(('pick' if left[x] > 0 else 'roll', depth))
        st.append(st[-1 - depth] if left[x] > 0 else st.pop(-1 - depth))

    for results, operands, code in listing.ops:
        for k, x in enumerate(operands):
            fetch(x, k)
        del st[len(st) - len(operands):]
        st.extend(results)
        toks += tokens(' '.join(code))
    frame = 0
    while frame < min(len(st), len(listing.outs)) and st[frame] == listing.outs[frame]:
        frame += 1
    for k, x in enumerate(listing.outs[frame:]):
        fetch(x, k)
    assert len(st) == len(listing.outs), f'{listing.name}: a value is neither used nor an output'
    return canonical(toks)


# ---------------------------------------------------------------------------
# Windows.

def window(values, toks, before, after):
    """The program of the code between two cuts, and what turns `gsr schedule`'s text for it back into code."""
    (s0, a0), (s1, a1) = before, after
    k = 0
    while k < min(len(s0), len(s1)) and s0[k] == s1[k]:
        k += 1
    ka = 0
    while ka < min(len(a0), len(a1)) and a0[ka] == a1[ka]:
        ka += 1
    lin, lout, ain, aout = s0[k:], s1[k:], a0[ka:], a1[ka:]
    if any(map(values.is_const, lin + lout + ain + aout)) or len(lin) > 24 or len(lout) > 24:
        return None
    st, alt = list(s0), list(a0)
    ops, made = [], set()
    for t in toks:
        if t[0] == 'op' and (t[1] in BINARY or t[1] in UNARY):
            args = tuple(st[-2:]) if t[1] in BINARY else (st[-1],)
            values.step(st, alt, t)
            if st[-1] not in made:
                made.add(st[-1])
                ops.append((st[-1], t[1], args))
        else:
            values.step(st, alt, t)
    if not 1 <= len(ops) <= 40:
        return None
    small = iter(range(16, 0, -1))
    wide = iter(range(17, 128))
    number, reads, lines = {}, {}, []

    def short(c):
        if c not in number:
            number[c] = next(small, None) or next(wide)
        return number[c]
    used = set(lout) | set(aout)
    for _, _, args in ops:
        used |= {a for a in args if not values.is_const(a)}
    for x in sorted(used):
        if x not in made and x not in lin and x not in ain:
            if x not in s0[:k]:
                return None
            reads[x] = next(wide)
            lines.append(f'v{x} = : {reads[x]}')
    for r, op, args in ops:
        if len(args) == 2 and values.is_const(args[1]):
            lines.append(f'v{r} = v{args[0]} : {short(args[1])} {op}')
        elif len(args) == 2 and values.is_const(args[0]) and op in COMMUTE:
            lines.append(f'v{r} = v{args[1]} : {short(args[0])} {op}')
        elif len(args) == 2 and values.is_const(args[0]):
            lines.append(f'v{r} = v{args[1]} : {short(args[0])} SWAP {op}')
        else:
            lines.append(f"v{r} = {' '.join(f'v{a}' for a in args)} : {op}")
    show = lambda s, a: ' '.join(f'v{x}' for x in s) + (' | ' + ' '.join(f'v{x}' for x in a) if a else '')
    text = f'in {show(lin, ain)}\nout {show(lout, aout)}\n' + '\n'.join(lines) + '\n'
    return text, {n: x for x, n in reads.items()}, {n: c for c, n in number.items()}, k


def solve(text, cost_mode='bytes'):
    try:
        p = subprocess.run([GSR, 'schedule', '/dev/stdin', '--asm', '--beam', '600', '--cost', cost_mode], input=text,
                           capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return None
    return p.stdout if p.returncode == 0 else None


def concrete(values, text, before, reads, number, k):
    """`gsr schedule`'s text for a window as code at its place in the script."""
    st, alt, out = list(before[0]), list(before[1]), []
    for t in tokens(text):
        if t[0] == 'push' and t[1].isdigit() and int(t[1]) in reads:
            t = ('pick', len(st) - 1 - max(p for p in range(k) if st[p] == reads[int(t[1])]))
        elif t[0] == 'push':
            t = ('push', values.key[number[int(t[1])]][1])
        values.step(st, alt, t)
        out.append(t)
    return canonical(out)


def improve(listing, toks, seconds, seed):
    values = Values(listing.ins)
    rng = random.Random(seed)
    per_byte = 1e4 / listing.runs
    cost_mode = 'varops' if per_byte < 500 else 'bytes'
    best = cost(values, toks, values.ins, (), per_byte)
    seen, stale, end = set(), 0, time.time() + seconds
    with cf.ThreadPoolExecutor(os.cpu_count()) as pool:
        while time.time() < end and stale < 8:
            states = values.run(toks, values.ins)
            pos = rng.randrange(0, min(25, len(toks)))
            cuts = [(0, pos)] if pos else []
            while pos < len(toks):
                n = rng.randrange(14, 50)
                cuts.append((pos, min(len(toks), pos + n)))
                pos += n
            jobs = []
            for i, j in cuts:
                w = window(values, toks[i:j], states[i], states[j])
                if w and w[0] not in seen:
                    seen.add(w[0])
                    jobs.append((i, j, w))
            found = list(pool.map(lambda job: solve(job[2][0], cost_mode), jobs))
            gained = 0
            for (i, j, w), text in sorted(zip(jobs, found), key=lambda x: -x[0][0]):
                if not text:
                    continue
                new = concrete(values, text, states[i], *w[1:])
                assert values.run(new, *states[i])[-1] == states[j], f'{listing.name}: a window does not fit'
                old = cost(values, toks[i:j], *states[i], per_byte)
                now = cost(values, new, *states[i], per_byte)
                if now < old or (now == old and rng.random() < 0.5):
                    gained += old - now
                    toks[i:j] = new
            best = cost(values, toks, values.ins, (), per_byte)
            stale = 0 if gained > 0 else stale + 1
    return toks, best


# ---------------------------------------------------------------------------
# Commands.

def check(name):
    """Whether `schedules/<name>.asm` computes its listing, and what `gsr schedule --verify` says."""
    code = subprocess.run([GSR, 'asm', os.path.join(DIR, name + '.asm')], capture_output=True, text=True).stdout
    p = subprocess.run([GSR, 'schedule', os.path.join(DIR, name + '.txt'), '--verify', '/dev/stdin'], input=code,
                       capture_output=True, text=True)
    return p.returncode == 0, (p.stdout + p.stderr).strip()


def pair_copy(base, pair):
    """Pair 0's code with the reads of pair 0's block moved to pair `pair`'s, BLOCK items further up.
    Pair 1 leaves pp_ and pm_ unreduced, so its two MODs on pp_ and pm_ are dropped."""
    listing = Listing(f'{base}0')
    values = Values(listing.ins)
    st, alt, out = list(values.ins), [], []
    toks = tokens(open(os.path.join(DIR, f'{base}0.asm')).read())
    drop_mods = set()
    if pair == 1:
        # Locate the MODs that produce the final two outputs (pp_, pm_).
        states = values.run(toks, values.ins)
        final_pp, final_pm = states[-1][0][-2], states[-1][0][-1]
        for i, t in enumerate(toks):
            if t == ('op', 'MOD') and states[i + 1][0][-1] in (final_pp, final_pm):
                drop_mods.add(i - 1)
                drop_mods.add(i)
    for i, t in enumerate(toks):
        if i in drop_mods:
            values.step(st, alt, t)
            continue
        if t[0] == 'pick' and 2 <= len(st) - 1 - t[1] < 2 + 3 * BLOCK:
            out.append(('pick', t[1] - BLOCK * pair))
        else:
            out.append(t)
        values.step(st, alt, t)
    return words(out)


def terms(listing):
    """The listing's values as terms, by name."""
    values = Values(listing.ins)
    name = dict(zip(listing.ins, values.ins))
    for res, operands, code in listing.ops:
        st = [name[x] for x in operands]
        for t in tokens(' '.join(code)):
            values.step(st, [], t)
        name.update(zip(res, st[len(st) - len(res):]))
    return values, name


def chord_prefix(listing):
    """add_plus0's operations up to where double0's code has only operations of add_plus0 left: a listing that ends
    on double0's stack there, and double0's code from there on."""
    values, name = terms(base := Listing('double0'))
    own = {name[r] for res, o, c in base.ops if (res, o, c) not in listing.ops for r in res}
    toks = tokens(open(os.path.join(DIR, 'double0.asm')).read())
    states = values.run(toks, values.ins)
    cut = max(i for i, t in enumerate(toks, 1) if t[1] in BINARY | UNARY and states[i][0][-1] in own)
    while cut < len(toks) and states[cut][1]:
        cut += 1
    label = {v: n for n, v in name.items()}
    listing.outs = [label[v] for v in states[cut][0]]
    needed, ops = set(listing.outs), []
    for op in reversed(listing.ops):
        if needed & set(op[0]):
            ops.insert(0, op)
            needed |= set(op[1])
    listing.ops = ops
    listing.runs += Listing('add_minus0').runs
    return listing, toks[cut:]


def minus_copy(pair):
    """add_plus's code for add_minus, whose listing has y + qy for each y + p - qy."""
    p = next(c for _, _, code in Listing('add_plus0').ops for c in code if len(c) == 66)
    text = open(os.path.join(DIR, f'add_plus{pair}.asm')).read()
    return re.sub(rf'(\d+ PICK) {p} ADD (\d+ PICK) SUB', r'\1 \2 ADD', text, count=2)


def search(selected, seconds):
    # add_plus0 ends with double0's code, so it follows double0.
    if 'double0' in selected and 'add_plus0' not in selected:
        selected.append('add_plus0')
    for name in sorted(selected, key=lambda name: name == 'add_plus0'):
        if any(name == f'{b}{k}' for b in PAIRS for k in (1, 2)) or name.startswith('add_minus'):
            continue
        listing, suffix = chord_prefix(Listing(name)) if name == 'add_plus0' else (Listing(name), [])
        base = name[:-1] if name[:-1] in PAIRS else None
        if base:
            listing.runs *= 3
        path = os.path.join(DIR, name + '.asm')
        start = tokens(open(path).read()) if not suffix and os.path.exists(path) and check(name)[0] else plain(listing)
        values = Values(listing.ins)
        before = cost(values, start, values.ins, (), 1e4 / listing.runs)
        best = (before, start)
        for seed in range(4):
            toks, c = improve(listing, list(best[1] if seed % 2 else start), seconds / 4, seed)
            best = min(best, (c, toks), key=lambda x: x[0])
        open(path, 'w').write(words(best[1] + suffix) + '\n')
        ok, msg = check(name)
        assert ok, f'{name}: {msg}'
        print(f'{name}: {before:,.0f} -> {best[0]:,.0f} ({msg})', flush=True)
        if base:
            for pair in (1, 2):
                open(os.path.join(DIR, f'{base}{pair}.asm'), 'w').write(pair_copy(base, pair) + '\n')
                ok, msg = check(f'{base}{pair}')
                assert ok, f'{base}{pair}: {msg}'
        for pair in range(3) if name == 'add_plus0' else ():
            open(os.path.join(DIR, f'add_minus{pair}.asm'), 'w').write(minus_copy(pair))
            ok, msg = check(f'add_minus{pair}')
            assert ok, f'add_minus{pair}: {msg}'


def main(argv):
    if argv[:1] == ['search'] and argv[1:]:
        args = argv[1:]
        seconds = 120.0
        if '--seconds' in args:
            i = args.index('--seconds')
            seconds = float(args[i + 1])
            del args[i:i + 2]
        search(args, seconds)
        return
    print(__doc__)
    sys.exit(2)


if __name__ == '__main__':
    main(sys.argv[1:])
