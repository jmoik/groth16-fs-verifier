#!/usr/bin/env python3
"""Trade committed bytes for unrolling charge in a Tapleaf 0xC2 macro script.

`gsr compress` minimizes committed bytes. Its grammar is deep, and every
reference visited while unrolling costs BASE (300) varops, as does every
instruction a reference substitutes into the main script. When a spend is
varops-bound, bytes are cheaper than that charge, so this pass inlines
declarations greedily, best varops saving per added byte first, while the funded
weight max(W, ceil((V + 500000) / 10000)) decreases. The output unrolls to the
same script.

usage: gsr_inline.py IN.hex OUT.hex --weight W --varops V
  W: weight of the spend without padding for IN; V: its varops at the exact budget.
"""
import argparse, json, sys

BASE = 300
OP_MACRO, OP_CALLMACRO = 0xD0, 0xD1


def read_cs(b, i):
    v = b[i]
    if v < 0xFD:
        return v, i + 1
    if v == 0xFD:
        return int.from_bytes(b[i + 1:i + 3], "little"), i + 3
    if v == 0xFE:
        return int.from_bytes(b[i + 1:i + 5], "little"), i + 5
    return int.from_bytes(b[i + 1:i + 9], "little"), i + 9


def cs(n):
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + n.to_bytes(2, "little")
    return b"\xfe" + n.to_bytes(4, "little")


def parse_seq(b):
    """Instructions as ('op', bytes) or ('ref', index)."""
    out, i = [], 0
    while i < len(b):
        op = b[i]
        if op == OP_CALLMACRO:
            idx, j = read_cs(b, i + 1)
            out.append(("ref", idx))
            i = j
            continue
        if 1 <= op <= 75:
            j = i + 1 + op
        elif op == 0x4C:
            j = i + 2 + b[i + 1]
        elif op == 0x4D:
            j = i + 3 + int.from_bytes(b[i + 1:i + 3], "little")
        elif op == 0x4E:
            j = i + 5 + int.from_bytes(b[i + 1:i + 5], "little")
        else:
            j = i + 1
        out.append(("op", bytes(b[i:j])))
        i = j
    return out


def parse(script):
    bodies, i = [], 0
    while i < len(script) and script[i] == OP_MACRO:
        n, j = read_cs(script, i + 1)
        bodies.append(parse_seq(script[j:j + n]))
        i = j + n
    return bodies, parse_seq(script[i:])


def encode(bodies, main):
    def seq(s):
        return b"".join(x[1] if x[0] == "op" else bytes([OP_CALLMACRO]) + cs(x[1]) for x in s)
    out = b""
    for body in bodies:
        e = seq(body)
        out += bytes([OP_MACRO]) + cs(len(e)) + e
    return out + seq(main)


def stats(bodies, main):
    """Per declaration: unrolled instructions, visits, main occurrences, total occurrences."""
    n = len(bodies)
    instr = [0] * n
    for k, body in enumerate(bodies):
        instr[k] = sum(1 if x[0] == "op" else instr[x[1]] for x in body)
    visits = [0] * n
    main_occ = [0] * n
    occ = [0] * n
    for x in main:
        if x[0] == "ref":
            visits[x[1]] += 1
            main_occ[x[1]] += 1
            occ[x[1]] += 1
    for k in range(n - 1, -1, -1):
        for x in bodies[k]:
            if x[0] == "ref":
                visits[x[1]] += visits[k]
                occ[x[1]] += 1
    return instr, visits, main_occ, occ


def charge(bodies, main):
    instr, visits, _, _ = stats(bodies, main)
    substituted = sum(instr[x[1]] for x in main if x[0] == "ref")
    references = sum(visits)
    length = len(encode([], expand_all(bodies, main)))
    write = 800 + 7 * ((length + 7) // 8 * 8)
    return (substituted + references) * BASE + write


def expand_all(bodies, main):
    memo = {}
    def ex(k):
        if k not in memo:
            memo[k] = [y for x in bodies[k] for y in (ex(x[1]) if x[0] == "ref" else [x])]
        return memo[k]
    return [y for x in main for y in (ex(x[1]) if x[0] == "ref" else [x])]


def inline(bodies, main, k):
    """Inline declaration k everywhere and renumber later declarations."""
    def sub(s):
        out = []
        for x in s:
            if x[0] == "ref" and x[1] == k:
                out.extend(bodies[k])
            else:
                out.append(x)
        return [("ref", x[1] - 1) if x[0] == "ref" and x[1] > k else x for x in out]
    new_bodies = [sub(b) for j, b in enumerate(bodies) if j != k]
    return new_bodies, sub(main)


def cleanup(bodies, main):
    """Collapse declarations referenced at most once (always lowers bytes and varops)."""
    changed = True
    while changed:
        changed = False
        _, _, _, occ = stats(bodies, main)
        for k in range(len(bodies) - 1, -1, -1):
            if occ[k] <= 1:
                bodies, main = inline(bodies, main, k)
                changed = True
                break
    return bodies, main


def main_():
    ap = argparse.ArgumentParser()
    ap.add_argument("inp")
    ap.add_argument("out")
    ap.add_argument("--weight", type=int, required=True)
    ap.add_argument("--varops", type=int, required=True)
    a = ap.parse_args()
    script = bytes.fromhex(open(a.inp).read().strip())
    bodies, main = parse(script)
    assert encode(bodies, main) == script, "round trip"
    base_bytes = len(script)
    unrolled_len = len(encode([], expand_all(bodies, main)))
    write_c = 800 + 7 * ((unrolled_len + 7) // 8 * 8)

    def fast_charge(nb, nm):
        instr, visits, _, _ = stats(nb, nm)
        substituted = sum(instr[x[1]] for x in nm if x[0] == "ref")
        return (substituted + sum(visits)) * BASE + write_c

    base_charge = fast_charge(bodies, main)
    exec_varops = a.varops - base_charge

    def funded(nb, nm):
        nbytes = len(encode(nb, nm))
        ch = fast_charge(nb, nm)
        w = a.weight + (nbytes - base_bytes)
        v = exec_varops + ch
        return max(w, -(-(v + 500_000) // 10_000)), w, v, nbytes, ch

    best = funded(bodies, main)
    steps = 0
    while True:
        cur_f, cur_w, cur_v, cur_b, _ = best
        _, visits, main_occ, occ = stats(bodies, main)
        moves = []
        # 1. Global inlining of declaration k.
        for k in range(len(bodies)):
            moves.append(cleanup(*inline(bodies, main, k)))
        # 2. Selective inlining of declaration k inside one hot caller j (all or one ref).
        for j, body in enumerate(bodies):
            if visits[j] == 0:
                continue
            counts = {}
            for x in body:
                if x[0] == "ref":
                    counts[x[1]] = counts.get(x[1], 0) + 1
            for k, cnt in counts.items():
                if occ[k] == cnt:
                    continue
                nb = [list(b) for b in bodies]
                nb[j] = [y for x in nb[j] for y in (bodies[k] if x[0] == "ref" and x[1] == k else [x])]
                moves.append(cleanup(nb, main))
                if cnt > 1:
                    nb2 = [list(b) for b in bodies]
                    out_j, done = [], False
                    for x in nb2[j]:
                        if not done and x[0] == "ref" and x[1] == k:
                            out_j.extend(bodies[k])
                            done = True
                        else:
                            out_j.append(x)
                    nb2[j] = out_j
                    moves.append(cleanup(nb2, main))
        # 3. Selective inlining of one occurrence of declaration k in main.
        for k in {x[1] for x in main if x[0] == "ref"}:
            if occ[k] == main_occ[k] and main_occ[k] == 1:
                continue
            nm, done = [], False
            for x in main:
                if not done and x[0] == "ref" and x[1] == k:
                    nm.extend(bodies[k])
                    done = True
                else:
                    nm.append(x)
            moves.append(cleanup([list(b) for b in bodies], nm))
        # Pick the best exact varops-per-byte move that improves funded weight (or bytes/varops at equal weight).
        best_move = None
        for nb, nm in moves:
            f = funded(nb, nm)
            if f[0] < cur_f or (f[0] == cur_f and (f[1] < cur_w or (f[1] == cur_w and f[2] < cur_v))):
                db = f[3] - cur_b
                dv = cur_v - f[2]
                # Cap useful varops savings at the byte frontier so large moves do not overshoot W == V.
                eff_dv = min(dv, max(0, cur_v - (f[1] * 10_000 - 500_000)))
                ratio = (eff_dv / db) if db > 0 else (1e12 + dv - db * 1e6)
                key = (ratio, -f[0], dv)
                if best_move is None or key > best_move[0]:
                    best_move = (key, nb, nm, f)
        if best_move is None:
            break
        _, bodies, main, best = best_move
        steps += 1
    out = encode(bodies, main)
    assert expand_all(*parse(out)) == expand_all(*parse(script)), "unrolls to the same script"
    open(a.out, "w").write(out.hex())
    json.dump({"inlined": steps, "bytes": len(out), "declarations": len(bodies),
               "unroll_charge": best[4], "est_weight": best[1], "est_varops": best[2],
               "est_funded": best[0]}, sys.stdout)
    print()


if __name__ == "__main__":
    main_()
