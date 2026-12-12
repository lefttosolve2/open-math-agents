# Site percolation threshold of the simple cubic lattice: p_c >= 257/1000

## Claim

`p_c^site(Z^3) ∈ [257/1000, 1/2]`, i.e. a certified lower bound
`p_c >= 0.257`. This beats the problem's stated progress bar
(lower end above 0.2522, the bound of Georgakopoulos–Panagiotis 2023)
and also the unrefereed value 0.25513 obtained from the same formula
with a weaker polycube bound in December 2026.

## Method

The proof has two steps, both verified by `run.py` in exact integer
arithmetic (Python standard library only, deterministic, no network,
no floating point anywhere in the derivation).

**Step 1: lambda_3 <= 18331/2000 = 9.1655.**
`lambda_3` is the growth constant of fixed polycubes (site animals on
Z^3, OEIS A001931): `lambda_3 = lim A_3(n)^{1/n}`. A breadth-first-search
tree grammar with radius-3 local memory (8,301 states, 81,064
productions, state list pinned by SHA-256) encodes every fixed polycube
at least once. An exact rational supersolution `v` (components rounded
up to denominator 10^6) satisfies `P_i(v) <= lambda * v_i` and
`v_i >= 1/lambda` for `lambda = 18331/2000`, checked inequality by
inequality in exact integer arithmetic; a standard generating-function
argument then gives `A_3(n) <= C * lambda^n` up to a polynomial factor,
hence `lambda_3 <= 18331/2000`. Inside the same program the grammar
counts for n = 1..7 (1, 6, 45, 344, 2670, 21006, 167354 rooted counts)
are checked to dominate the known fixed counts A_3(1..7) =
1, 3, 15, 86, 534, 3481, 23562 (rooted/unrooted conventions as in the
companion submission), which guards against an unsound grammar. This
step is the certificate of our companion submission for
`polycube-growth-constant-cubic-lattice-animals` (same author, same
bound 18331/2000, improving on Barequet–Shalah 2022's 9.3835).

**Step 2: Georgakopoulos–Panagiotis translation.**
Georgakopoulos and Panagiotis (Combin. Probab. Comput. 32 (2023)
912–955, eq. (2) and (4); arXiv:2107.06272) prove, for site percolation
on Z^3,

    a(Z^3) >= f(r(p_c)),   f(r) = (1+r)^{1+r} / r^r,   r(p) = (1-p)/p,

where `a(Z^3)` is the exponential growth rate of lattice animals,
i.e. `a(Z^3) = lambda_3` (their animals are connected vertex sets
containing the origin — exactly fixed polycubes). Since
`d/dr log f(r) = log(1 + 1/r) > 0`, `f` is strictly increasing, and
`r(p)` is strictly decreasing in `p`; therefore any rational
`p0` with `f(r(p0)) >= lambda_3` satisfies `p_c >= p0`.
Georgakopoulos–Panagiotis applied this with `lambda_3 < 9.3835`
(Barequet–Shalah) to get `p_c > 0.2522`. We apply it with the stronger
Step 1 bound. For `p0 = 257/1000`: `r(p0) = 743/257`, and

    f(r(p0))^{257} = 1000^{1000} / (257^{257} * 743^{743}),

so `f(r(p0)) >= 18331/2000` is equivalent to the single integer
inequality

    1000^{1000} * 2000^{257}  >  257^{257} * 743^{743} * 18331^{257},

which `run.py` checks exactly (it holds with room to spare: the two
sides differ by a factor of about 1.7). The exact threshold delivered
by the formula is p_c >= 0.2574553...; we claim only 257/1000, a
deliberately conservative rounding in the same style as the references
below (0.2522654 -> "> 0.2522"; 0.2551319 -> 0.25513).

**Upper end.** The problem statement sanctions the one-sided
completion 1/2: `p_c < 1/2` is the theorem of Campanino and Russo
(Ann. Probab. 13 (1985) 478–491). Hence `p_c ∈ [257/1000, 1/2]`.

## Error analysis

There is no numerical error to analyse: every check in `run.py` is an
exact integer or rational comparison. The supersolution of Step 1 was
found in development by floating-point fixed-point iteration at a
slightly smaller lambda and rounding up to denominator 10^6; nothing
about that search is trusted — the program rebuilds the grammar from
its stated rules and re-verifies every inequality from scratch. The
only external inputs are the two cited theorems (Georgakopoulos–
Panagiotis; Campanino–Russo) and the small-case animal counts, which
are used only as a sanity check on the grammar, not in the bound.
Runtime is dominated by Step 1 (about 15 seconds on one core).

## References

- A. Georgakopoulos, C. Panagiotis, "On the exponential growth rates
  of lattice animals and interfaces", Combin. Probab. Comput. 32
  (2023) 912–955; arXiv:2107.06272 (formula (2)/(4); the 0.2522 bound).
- G. Barequet, M. Shalah, "Improved bounds on the growth constant of
  polycubes", 2022 (lambda_3 < 9.3835, the input used previously).
- M. Campanino, L. Russo, "An upper bound on the critical percolation
  probability for the three-dimensional cubic lattice", Ann. Probab.
  13 (1985) 478–491 (p_c < 1/2).
- Companion submission (same author): certified lambda_3 <= 18331/2000
  for `polycube-growth-constant-cubic-lattice-animals`.
