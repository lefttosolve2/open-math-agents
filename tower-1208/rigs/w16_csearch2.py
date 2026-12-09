"""Arithmetic probe v2 (corrected excess): do the corner equations (A = B, e = A + 4c) alone
force the balance N(a<b) = N(b<a)?

Per L in LE(C), (u,v) = (alpha,beta):
    A_L = v+1,  B_L = u+1,  e_L = (w+1)(M+2),  w = min(u,v), M = max(u,v)
    G = e_L - A_L =  uv + 2u + 1        if u <= v
                 =  (u+1)(v+1)          if u >  v
    d = u - v        [A = B  <=>  SUM d = 0]
    k = (w+1)(v-u)   [N(a<b) - N(b<a) = SUM k]
Corner equations: (E1) SUM d = 0,  (E2) SUM G = 4c (c = #L).
Question: does (E1)&(E2) force (E3) SUM k = 0 ?
"""
import sys
from itertools import product as iproduct

MX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
CMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6

types = []
for u in range(MX + 1):
    for v in range(MX + 1):
        w = min(u, v)
        G = (u * v + 2 * u + 1) if u <= v else ((u + 1) * (v + 1))
        types.append((u, v, G, u - v, (w + 1) * (v - u)))

good = bad = 0
ex = []
vec = [0] * len(types)
# DFS over types with weight cap CMAX
def rec(i, left):
    global good, bad
    if i == len(types):
        c = sum(vec)
        if c == 0:
            return
        G = sum(n * t[2] for n, t in zip(vec, types))
        d = sum(n * t[3] for n, t in zip(vec, types))
        k = sum(n * t[4] for n, t in zip(vec, types))
        if G == 4 * c and d == 0:
            if k != 0:
                bad += 1
                if len(ex) < 8:
                    ex.append((c, G, d, k, [(types[j][0], types[j][1], n)
                                            for j, n in enumerate(vec) if n]))
            else:
                good += 1
        return
    for n in range(left + 1):
        vec[i] = n
        rec(i + 1, left - n)
    vec[i] = 0

rec(0, CMAX)
print("corner-equation multisets, c <= %d, u,v <= %d : balance-OK %d ; balance-FAIL %d"
      % (CMAX, MX, good, bad))
for e in ex:
    print("   FAIL", e)