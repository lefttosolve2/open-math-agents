# cubic-lattice-site-percolation-threshold: certified lower bound 0.258

Problem: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold

## Result

`run.py` certifies

    129/500 = 0.258  <=  p_c^site(Z^3)  <=  1/2.

Only the lower end is computed here. The upper end `1/2` is the Campanino–Russo
theorem (Ann. Probab. 13 (1985) 478–491), which the brief allows for a one-sided
bound. The lower end improves on the best bound in the literature quoted by the
brief, `0.2522` (Georgakopoulos–Panagiotis, Combin. Probab. Comput. 32 (2023)).

The proof is self-contained and elementary: it does not use any published
enumeration or any theorem beyond independence of the site variables. The
computer part is a finite linear system that is **generated and checked in exact
integer arithmetic** inside `run.py` (about 12 s, 140 MB, one core; Python 3.12
standard library plus NumPy; no input files, no network).

## What is proved

**Theorem.** At `p = 129/500`, the open cluster `C(0)` of the origin satisfies
`E[|C(0)| ; 0 open] < infinity`. Hence `theta(129/500) = 0`, and since
`p_c = sup{p : theta(p) = 0}`, `p_c >= 129/500`.

(The last step uses only the definition: a cluster with finite expected size is
almost surely finite.)

## Definitions

Sites of `Z^3` are open with probability `p` independently. A **state** is a pair
`(R, F)` of disjoint finite sets of sites with `R` non-empty: `R` are *roots*
(regarded as open), `F` are *forbidden* sites (regarded as closed).

`C(R; F)` is the set of sites `y` that can be joined to `R` by a nearest-neighbour
path all of whose vertices outside `R` are open and not in `F` (so `R ⊆ C(R;F)`).
It is a function of the states of the sites outside `R ∪ F` only. Put
`N(R;F) = |C(R;F)|` (possibly infinite) and, for an integer `n >= 1`,

    chi_n(R; F) = E[ min(N(R;F), n) ]      (finite: it is at most n).

Conditionally on the origin being open, `C(0) = C({0}; ∅)`.

## The five lemmas

**L1 (symmetry, monotonicity).** `chi_n` is invariant under lattice translations
and the 48 coordinate permutations/sign changes, because they preserve the
product measure and adjacency. If `F' ⊆ F` then `C(R;F) ⊆ C(R;F')`, so
`chi_n(R;F) <= chi_n(R;F')`: forbidden sites may be forgotten.

**L2 (split).** Let `r ∈ R` and let `c_1..c_k` be the neighbours of `r` that are
not in `R ∪ F` ("fresh"). For a subset `S` of them (those that are open) and
`S' = {c_1..c_k} \ S` (closed), on that event `C(R;F) = C(R ∪ S; F ∪ S')`:
an open fresh neighbour is adjacent to the root `r`, so it may be treated as a
root; a closed one can be on no admissible path, so it may be treated as
forbidden. The right-hand side depends only on sites outside
`R ∪ F ∪ {c_1..c_k}`, which are independent of the `c_i`. Therefore, exactly,

    chi_n(R;F) = sum_S p^|S| (1-p)^(k-|S|) chi_n(R ∪ S; F ∪ S').

**L3 (remove).** If every neighbour of `r ∈ R` lies in `R ∪ F`, then
`C(R;F) = {r}` when `R = {r}`, and otherwise `C(R;F)` is the disjoint union of
`{r}` and `C(R \ {r}; F ∪ {r})`. (Take an admissible path from `R` to `y != r`
and its last vertex in `R`; it cannot be `r`, since the next vertex would be a
neighbour of `r` outside `R ∪ F`; after it the path avoids `r`.) Hence
`min(N, n) <= 1 + min(N', n)`.

**L4 (cut).** If `R = G_1 ⊔ ... ⊔ G_l`, then
`C(R;F) ⊆ ⋃_i C(G_i; F ∪ (R \ G_i))`. (For `y ∈ C(R;F)` take an admissible path
and its last vertex in `R`, say in `G_i`; the rest of the path avoids `R` and
`F` and is open.) Hence `min(N, n) <= sum_i min(N_i, n)`.

**L5 (supersolution).** Let `S` be a finite set of states and suppose that for
every `s ∈ S` and every `n`

    chi_n(s) <= 1 + sum_{t ∈ S} M[s][t] chi_n(t),     M[s][t] >= 0.

If a vector `x > 0` satisfies `x_s >= 1 + sum_t M[s][t] x_t` for all `s`, then
`chi_n(s) <= x_s` for all `s` and `n`. *Proof.* Put `d = chi_n - x` (finite);
then `d_s <= sum_t M[s][t] d_t`. If `c = max_s d_s/x_s > 0` is attained at `s`,
then `d_s <= c sum_t M[s][t] x_t <= c (x_s - 1) < c x_s = d_s`, a contradiction.
By monotone convergence `E N(s) = lim_n chi_n(s) <= x_s`.

## What run.py does

`expand(state)` produces one inequality for the state `(R,F)`:

1. pick the root `r = R[0]`; **L2** on all its fresh neighbours (`2^k` cases,
   weight `p^j (1-p)^(k-j)` when `j` of them are open);
2. **L3**: `r` now has no fresh neighbour, contributes `1`, and becomes forbidden;
3. **L4**: the remaining roots are partitioned into groups of at most
   `M_MAX = 3` roots (`partition`; the code asserts it is a partition), every
   group seeing the other roots as forbidden;
4. **L1**: forbidden sites at L1-distance more than `RHO = 2` from all roots of
   the group are forgotten, and the state is replaced by its canonical
   representative under translations and the 48 symmetries.

Since the weights in step 1 sum to 1, this gives
`chi_n(s) <= 1 + sum_t M[s][t](p) chi_n(t)` with
`M[s][t] = sum (multiplicity) p^j (1-p)^(k-j)`. Starting from `({0}, ∅)` and
expanding every new state closes up after **13570 states** (112237 non-zero
coefficients). `M_MAX`, `RHO`, the choice of `r` and the partition are heuristics:
any choice gives valid inequalities; they only decide how strong the bound is.

## Error analysis (there are no rounding errors in the proof)

* With `p = P/Q = 129/500`, every coefficient is `W[s][t] / Q^6` with the exact
  integer `W[s][t] = sum mult * P^j (Q-P)^(k-j) Q^(6-k)` (`k <= 6`).
* NumPy floating point is used **only** to guess `x` (fixed-point iteration of
  `x = 1 + Mx`). The guess is inflated by `1e-6` and rounded up to integers
  `X_s` over the denominator `D = 10^9`.
* `verify` then checks, with Python integers,
  `Q^6 X_s >= Q^6 D + sum_t W[s][t] X_t` and `X_s > 0` for every state. This is
  exactly the hypothesis of L5 for `x_s = X_s / D`. If it fails, the program
  exits with status 1 and prints no interval.

The certified bound is `E[|C(0)| | 0 open] <= 3237.97` at `p = 0.258` (the
system's own threshold is about `0.25816`, so `0.258` is close to the limit of
this particular system; larger `M_MAX`/`RHO` would give more but do not fit the
sandbox comfortably).

## What a reviewer should check

* Lemmas L1–L5 above (each is a few lines).
* That `expand` applies exactly those rules: the fresh list is the neighbours of
  `r` outside `R ∪ F`; `F2` contains the closed fresh sites and `r`; each group
  gets the other roots added to its forbidden set; truncation only *removes*
  forbidden sites.
* That `canonical` only applies translations and signed coordinate permutations
  to both sets simultaneously.
* That `integer_matrix` and `verify` are exact integer arithmetic.

## Sanity checks made while developing (not part of the proof)

* In dimension 1 the same generator gives the exact value
  `E[|C| | open] = (1+p)/(1-p)`; in dimension 2 it gives thresholds below the
  known `p_c^site(Z^2) ≈ 0.5927` (0.478 with 367 states).
* At `p = 0.22`, Monte Carlo estimates of `E N(R;F)` for the root and 40 random
  states of this system were all below the computed `x_s` (e.g. root: 9.56 ± 0.06
  against the bound 11.96).
* Feeding `verify` the same vector deflated by `1e-6` makes it fail, as it should.

## Limits of the claim

This is a bound, not the value: numerically `p_c ≈ 0.3116`. Nothing is claimed
about the upper end beyond the cited theorem.
