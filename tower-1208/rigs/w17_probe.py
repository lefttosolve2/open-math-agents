r"""probe: at n = 3..5, print every point window with e = 2eC, with the full lambda(Q)
table computed twice: (a) by the ext[] split identity, (b) by brute-force permutation
enumeration of Q.  Confirms or refutes the grid face of w17_beta3."""
import struct, sys
from itertools import permutations
from fractions import Fraction
import w17_beta3 as B


def brute_pairs(rows):
    n = len(rows)
    N = [[0] * n for _ in range(n)]
    cnt = 0
    for perm in permutations(range(n)):
        pos = {v: k for k, v in enumerate(perm)}
        ok = True
        for j in range(n):
            r = rows[j]
            while r:
                b = r & -r
                i = b.bit_length() - 1
                r ^= b
                if pos[i] > pos[j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
            for i in range(n):
                for j in range(n):
                    if pos[i] < pos[j]:
                        N[i][j] += 1
    return N, cnt


for n in (3, 4, 5):
    print("== n =", n)
    for rows in B.read_bin(n):
        ext = B.ext_table(rows)
        full = (1 << n) - 1
        eP = ext[full]
        for x in range(n):
            if rows[x] & full:
                continue
            Cm = full ^ (1 << x)
            if Cm == 0:
                continue
            ok = True
            for i in range(n):
                if not (Cm >> i & 1):
                    continue
                for j in range(n):
                    if (rows[j] >> i & 1) and not (Cm >> j & 1):
                        ok = False
            if not ok:
                continue
            eC = ext[Cm]
            if eP != 2 * eC:
                continue
            q = B.q_of(rows, x)
            Nb, mu = brute_pairs(q)
            Nd, extq, idl = B.pair_counts(q)
            same = (Nb == Nd)
            bad = []
            for i in range(n + 1):
                for j in range(i + 1, n + 1):
                    if (q[j] >> i & 1) or (q[i] >> j & 1):
                        continue
                    if 3 * Nb[i][j] not in (mu, 2 * mu):
                        bad.append((i, j, Nb[i][j], mu, str(Fraction(Nb[i][j], mu))))
            print(f"  rows={rows} x={x} e={eP} eC={eC} mu={mu} brute==dp:{same} bad={bad}")