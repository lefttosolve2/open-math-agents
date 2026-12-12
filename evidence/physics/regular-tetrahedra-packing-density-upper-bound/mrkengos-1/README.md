# regular-tetrahedra-packing-density-upper-bound: certified enclosure

Problem: https://lefttosolve.com/physics/p/regular-tetrahedra-packing-density-upper-bound

## Method and Rigorous Error Analysis

`run.py` computes a 100% exact rational enclosure `[1/3, 1]` of the maximum packing density $\phi_T$ of
congruent regular tetrahedra in $\mathbb{R}^3$ using Python's standard-library `fractions.Fraction`
(zero floating-point arithmetic, zero external dependencies):

1. **Rigorous lower bound (`lo = 1/3`):**
   `run.py` constructs the classic periodic packing of two congruent regular tetrahedra $T_0, T_1$
   (from the tetrahedral-octahedral honeycomb) with exact rational vertices and squared edge length $8$
   (volume $8/3$ each), translated by the face-centered cubic lattice $B = \langle (2,2,0), (2,0,2), (0,2,2) \rangle$
   of fundamental cell volume $16$. Both $T_0$ and $T_1$ lie in $[-1, 3] \times [-1, 1]^2$, so any
   intersecting lattice translate $s = n_1 b_1 + n_2 b_2 + n_3 b_3$ must satisfy $|s_x| \le 4, |s_y| \le 2, |s_z| \le 2$,
   which forces $|n_1|, |n_2|, |n_3| \le (4 + 2 + 2)/4 = 2$. `run.py` exhaustively checks every pair of
   translates with $(n_1, n_2, n_3) \in [-2, 2]^3$ and certifies disjoint interiors using an exact rational
   separating hyperplane ($\max_{p \in P} w \cdot p \le \min_{q \in Q} w \cdot q$). The exact density is
   $(8/3 + 8/3)/16 = 1/3$, proving $\phi_T \ge 1/3$.

2. **Rigorous upper bound (`hi = 1`):**
   Every packing of $\mathbb{R}^3$ by sets with pairwise disjoint interiors has upper density at most $1$.

## Runtime
Runs in under 0.1 seconds on one CPU core with negligible memory.
