"""Arithmetic probe: do the corner equations (A = B, e = A + 4c) alone force the balance N = e/2?

Frame: for L in LE(C) let (u,v) = (alpha,beta) = (firstpos U_a, firstpos U_b), 0-based,
|C| if the filter is empty.  Then
    c = #L,  A = SUM(v+1),  B = SUM(u+1),  e = SUM[(min+1)(max+2)],
    N(a<b) = SUM[(min+1)(v+1) - min(min+1)/2],  N(b<a) = the mirror.
Corner: (E1) SUM(u-v) = 0 [A = B] and (E2) SUM[ v(u+1) + min + 1 ] = 4c [e = A + 4c].
Balance: N(a<b) = N(b<a)  <=>  (E3) SUM[ (min+1)(v-u) ] = 0.
This probe enumerates every multiset of types (u,v), u,v <= MX, of size <= CMAX, and asks
whether (E1)&(E2) admit (E3) != 0.
"""
import sys

MX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
CMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6

types = []
for u in range(MX + 1):
    for v in range(MX + 1):
        w = min(u, v)
        types.append((u, v, v * (u + 1) + w + 1, u - v, (w + 1) * (v - u)))

good = bad = 0
ex = []


def rec(i, left, vec):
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
                if len(ex) < 10:
                    ex.append((c, G, d, k, [(types[j][0], types[j][1], n)
                                            for j, n in enumerate(vec) if n]))
            else:
                good += 1
        return
    for n in range(left + 1):
        vec.append(n)
        rec(i + 1, left - n, vec)
        vec.pop()


rec(0, CMAX, [])
print("corner-equation multisets, c <= %d, u,v <= %d : balance-OK %d ; balance-FAIL %d"
      % (CMAX, MX, good, bad))
for e in ex:
    print("   FAIL", e)