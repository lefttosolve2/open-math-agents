"""Arithmetic probe v3: with the extra rigidity A = B = 2c (equivalently SUM u = SUM v = c),
do the corner equations force the balance N(a<b) = N(b<a) ?

Conditions:  (E1') SUM u = c and SUM v = c ;  (E2) SUM G = 4c ;  conclusion (E3) SUM k = 0.
Also reports the weaker set (E1) SUM(u-v)=0 with (E2), for contrast.
"""
import sys

MX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
CMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6

types = []
for u in range(MX + 1):
    for v in range(MX + 1):
        w = min(u, v)
        G = (u * v + 2 * u + 1) if u <= v else ((u + 1) * (v + 1))
        types.append((u, v, G, u - v, (w + 1) * (v - u), u, v))

ok2 = bad2 = ok1 = bad1 = 0
ex = []
vec = [0] * len(types)


def rec(i, left):
    global ok2, bad2, ok1, bad1
    if i == len(types):
        c = sum(vec)
        if c == 0:
            return
        G = sum(n * t[2] for n, t in zip(vec, types))
        d = sum(n * t[3] for n, t in zip(vec, types))
        k = sum(n * t[4] for n, t in zip(vec, types))
        su = sum(n * t[5] for n, t in zip(vec, types))
        sv = sum(n * t[6] for n, t in zip(vec, types))
        if G == 4 * c and d == 0:
            if k == 0:
                ok1 += 1
            else:
                bad1 += 1
        if G == 4 * c and su == c and sv == c:
            if k == 0:
                ok2 += 1
            else:
                bad2 += 1
                if len(ex) < 8:
                    ex.append((c, G, su, sv, k, [(types[j][0], types[j][1], n)
                                                 for j, n in enumerate(vec) if n]))
        return
    for n in range(left + 1):
        vec[i] = n
        rec(i + 1, left - n)
    vec[i] = 0


rec(0, CMAX)
print("c<=%d, u,v<=%d :  [SUM(u-v)=0, SUM G=4c]  ok %d / fail %d ;"
      "   [SUM u=SUM v=c, SUM G=4c]  ok %d / fail %d"
      % (CMAX, MX, ok1, bad1, ok2, bad2))
for e in ex:
    print("   FAIL(A=2c-class)", e)