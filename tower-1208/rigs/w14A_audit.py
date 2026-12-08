#!/usr/bin/env python3
"""w14A_audit.py - adversarial desk A (2026-12-07) independent checks for TOWER-PAPER-20261206.

Zero hand arithmetic: every number quoted in TOWER-ADVERSARIAL-A-20261207.md is
printed by this script. Standalone (no shop imports).

Checks
  A1  A000930 values, the paper's n=3..14 list, and the two binomial sums in §1/§6.
  A2  exhaustive labelled-poset census n=3..6, unlabeled classes, under
      (a) the paper's §1 definition (grid only) and
      (b) the rig definition of FENCE-BASECASES §1.1 / w13q tight_child:
          T>=3, 3|T, no 3N strictly inside (T,2T), >=1 pair with 3N in {T,2T}.
  A3  the §4 step-4(d) inference "mean pos = 3/2 => pos in {1,2}" - counterexample
      plus the exact permutation-sum identity that repairs it.
"""
import math
from itertools import combinations, permutations
from functools import lru_cache


def a000930(n):
    a = [1, 1, 1]
    for i in range(3, n + 1):
        a.append(a[i - 1] + a[i - 3])
    return a[n]


def all_posets(n):
    pairs = list(combinations(range(n), 2))
    out = []
    for mask in range(1 << len(pairs)):
        rel = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        R = set(rel)
        ok = True
        for a, b in rel:
            for c, d in rel:
                if b == c and (a, d) not in R:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(R)
    return out


def closure(R):
    cl = set(R)
    ch = True
    while ch:
        ch = False
        for a, b in list(cl):
            for c, d in list(cl):
                if b == c and (a, d) not in cl:
                    cl.add((a, d))
                    ch = True
    return cl


def le_count(n, R):
    rel = closure(R)
    if any((b, a) in rel for a, b in rel):
        return 0
    full = (1 << n) - 1

    @lru_cache(None)
    def f(S):
        if S == full:
            return 1
        t = 0
        for x in range(n):
            if S >> x & 1:
                continue
            if all((S >> y & 1) for (y, z) in rel if z == x):
                t += f(S | 1 << x)
        return t

    return f(0)


def canon(n, R):
    best = None
    for p in permutations(range(n)):
        s = tuple(sorted((p[a], p[b]) for a, b in R))
        if best is None or s < best:
            best = s
    return best


def A1():
    print("== A1: count law ==")
    vals = [a000930(n) for n in range(3, 15)]
    print("A000930(3..14)      :", vals)
    print("A000930(n)-1        :", [v - 1 for v in vals])
    paper = [1, 2, 3, 5, 8, 12, 18, 27, 40, 59, 87, 128]
    print("paper §1 list       :", paper)
    print("paper list == A000930-1:", [v - 1 for v in vals] == paper)
    for n in range(3, 15):
        s0 = sum(math.comb(n - 2 * k, k) for k in range(0, n // 3 + 1))
        s1 = sum(math.comb(n - 2 * k, k) for k in range(1, n // 3 + 1))
        print(f"n={n:2d}  sum_k>=0={s0:4d}  sum_k>=1={s1:4d}  "
              f"(sum_k>=1)-1={s1-1:4d}  A(n)-1={a000930(n)-1:4d}")


def A2():
    print("\n== A2: rig census vs paper §1 definition ==")
    for n in range(3, 7):
        rig, grid, extra = {}, {}, []
        for R in all_posets(n):
            e = le_count(n, R)
            if e == 0:
                continue
            on, has3 = True, False
            for u, v in combinations(range(n), 2):
                Nu = le_count(n, R | {(u, v)})
                l1, l2 = Nu / e, 1 - Nu / e
                for l in (l1, l2):
                    r = round(l * 3)
                    if r not in (0, 1, 2, 3) or abs(l - r / 3) > 1e-9:
                        on = False
                if any(abs(l - 1 / 3) < 1e-9 or abs(l - 2 / 3) < 1e-9 for l in (l1, l2)):
                    has3 = True
                if not on:
                    break
            if not on:
                continue
            k = canon(n, R)
            grid[k] = (R, e, has3)
            if e >= 3 and e % 3 == 0 and has3:
                rig[k] = (R, e)
        for k in grid:
            if k not in rig:
                extra.append((len(grid[k][0]), grid[k][1], grid[k][2]))
        print(f"n={n}: rig classes={len(rig)}  grid-only(§1) classes={len(grid)}  "
              f"extra grid-only rows (n_rel,e,has_third)={extra}")


def A3():
    print("\n== A3: step 4(d) inference ==")
    # a distribution on {1,2,3} with mean exactly 3/2 that takes value 3
    p1, p3 = 0.75, 0.25
    print("counterexample: P(1)=%s, P(3)=%s -> mean=%s (a 3 occurs, mean is 3/2)"
          % (p1, p3, p1 * 1 + p3 * 3))
    # the repair: in each extension the N positions are a permutation of 1..N
    for N in range(2, 7):
        perms_ = list(permutations(range(1, N + 1)))
        means = [sum(p[i] for p in perms_) / len(perms_) for i in range(N)]
        print(f"N={N}: per-element mean positions={means} (all equal to (N+1)/2="
              f"{(N+1)/2}); sum of means={sum(means)} == N(N+1)/2={N*(N+1)//2}")
    print("=> every c in S having mean 3/2 forces (N+1)/2=3/2, N=2, |S|=1;"
          " the paper's stated intermediate ('pos in {1,2} for all c and all"
          " extensions') does not follow from the mean alone.")


if __name__ == "__main__":
    A1()
    A2()
    A3()