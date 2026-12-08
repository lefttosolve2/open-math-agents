"""Desk 7 probe W1: hand-candidate chain3-window naive Q at |P|=4.

P = {x1<x2<x3} chain ideal D, c isolated point (c in C), z < c, z perp x1,x2,x3.
Encode: bit j of rows[i] <=> j < i.  0=x1,1=x2,2=x3,3=c,4=z.
P rows: (0, {0}, {0,1}, 0, 0)  -- C={c}, D={x1,x2,x3} chain.
Q rows: (0, {0}, {0,1}, {4}, 0)  -- z < c.
GP841: print e, all pair fractions, naive/tight flags, tower flags.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w6b_lean10 as L

Prows = (0, 1, 3, 0, 0)
Qrows = (0, 1, 3, 16, 0)   # rows[3] = {z=4} -> bit4 = 16


def pair_table(rows, name):
    n = len(rows)
    T, N = W.pair_counts(rows)
    print(f"--- {name}: e={T}")
    bad = []
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            rel = (rows[y] >> x & 1)  # x < y in transitive closure? rows closed
            v = N[x][y]
            g = v and __import__("math").gcd(v, T) or 1
            print(f"  lam({x},{y}) = {v}/{T} = {v/T:.4f}" + ("  [comparable x<y]" if rel else ""))
            if rel:
                continue
            if 3 * v > T and 3 * v < 2 * T:
                bad.append((x, y, v, T))
    print(f"  interior pairs (band): {bad}")
    print(f"  NAIVE = {len(bad)==0},  e>=3={T>=3}")
    return T, bad


T_p, bp = pair_table(Prows, "P (order 4)")
T_q, bq = pair_table(Qrows, "Q = P+z below C={c} (order 5)")

# ideals + star values for D = {x1,x2,x3} = mask 0b0111 = 7
idl, mu, nu = W.mu_all(Prows)
D = 0b0111
print("--- mu(D) =", mu[D], " (must equal e(Q) =", T_q, ")")
up = W.up_masks(Prows)
for r in range(3):
    num = mu[D & ~up[r]]
    print(f"  star sigma(x{r+1}) = {num}/{mu[D]}")

twP, tP = W.is_tower(Prows)
twQ, tQ = W.is_tower(Qrows)
print("P tower:", twP, "Q tower:", twQ)
print("P interior pairs:", bp)
print("shape D:", L.chain_len(Prows, D))
print("VERDICT: Q naive with chain3 window:", (len(bq) == 0 and len(bp) == 0))
