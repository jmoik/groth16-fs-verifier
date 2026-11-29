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
    base_bytes, base_charge = len(script), charge(bodies, main)
    exec_varops = a.varops - base_charge
    def funded(nbytes, ch):
        w = a.weight + (nbytes - base_bytes)
        v = exec_varops + ch
        return max(w, -(-(v + 500_000) // 10_000)), w, v
    best = funded(base_bytes, base_charge)
    steps = 0
    while True:
        instr, visits, main_occ, occ = stats(bodies, main)
        ranked = []
        # 1. Global inlining of declaration k.
        for k, body in enumerate(bodies):
            body_len = len(encode([], body))
            ref_len = 1 + len(cs(k))
            added = occ[k] * (body_len - ref_len) - (1 + len(cs(body_len)) + body_len)
            direct = sum(1 for x in body if x[0] == "op")
            saved = BASE * (visits[k] + main_occ[k] * direct)
            if saved > 0:
                ranked.append((saved / max(added, 0.5), "global", k, -1))
        # 2. Selective inlining of declaration k inside one hot caller j.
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
                body_len = len(encode([], bodies[k]))
                ref_len = 1 + len(cs(k))
                added = cnt * (body_len - ref_len)
                saved = BASE * cnt * visits[j]
                if saved > 0:
                    ranked.append((saved / max(added, 0.5), "sel", k, j))
        # 3. Selective inlining of one occurrence of declaration k in main.
        mcounts = {}
        for x in main:
            if x[0] == "ref":
                mcounts[x[1]] = mcounts.get(x[1], 0) + 1
        for k, cnt in mcounts.items():
            if occ[k] == cnt:
                continue
            body_len = len(encode([], bodies[k]))
            ref_len = 1 + len(cs(k))
            added = body_len - ref_len
            direct = sum(1 for x in bodies[k] if x[0] == "op")
            saved = BASE * (1 + direct)
            if saved > 0:
                ranked.append((saved / max(added, 0.5), "main1", k, -1))
        ranked.sort(reverse=True)
        # Apply the best-ratio inlining that lowers the funded weight (or varops at equal weight).
        for _, kind, k, j in ranked:
            if kind == "global":
                nb, nm = inline(bodies, main, k)
            elif kind == "sel":
                nb = [list(b) for b in bodies]
                nb[j] = [y for x in nb[j] for y in (bodies[k] if x[0] == "ref" and x[1] == k else [x])]
                nm = main
            else:
                nb = bodies
                nm, done = [], False
                for x in main:
                    if not done and x[0] == "ref" and x[1] == k:
                        nm.extend(bodies[k])
                        done = True
                    else:
                        nm.append(x)
            f = funded(len(encode(nb, nm)), charge(nb, nm))
            if f[0] < best[0] or (f[0] == best[0] and f[2] < best[2]):
                bodies, main, best = nb, nm, f
                steps += 1
                break
        else:
            break
    out = encode(bodies, main)
    assert expand_all(*parse(out)) == expand_all(*parse(script)), "unrolls to the same script"
    open(a.out, "w").write(out.hex())
    json.dump({"inlined": steps, "bytes": len(out), "declarations": len(bodies),
               "unroll_charge": charge(bodies, main), "est_weight": best[1], "est_varops": best[2],
               "est_funded": best[0]}, sys.stdout)
    print()


if __name__ == "__main__":
    main_()
