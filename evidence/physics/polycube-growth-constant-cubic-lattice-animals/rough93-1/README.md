# Certified bounds for fixed polycube growth

The exact enclosure is **[7.3338640522148703, 8.7969]**. Relative to the previous 8.79825 upper bound, this version keeps 3,000 further forbidden-shell choices in the same marked-animal grammar. They are selected by how often each next shell occurred among the previous grammar's child resolutions. The grammar independently regenerates 181,331 states and 2,360,849 terms, and the checker verifies every row by exact integer arithmetic.

The upper checker adapts [PR 245867 by sramaplescip97-stack](https://github.com/lefttosolve2/open-math-agents/pull/245867), commit 1967e4f00ca5bf4152f2cf791e9e4f4c77fd89de. The lower calculation adapts [PR 236604 by theopavlove](https://github.com/lefttosolve2/open-math-agents/pull/236604), commit e2758121c3c4547dceb37f50997bddbcc8548587. Both are credited under the repository Apache-2.0 license.

## Part U: upper bound

### Marked animals

For finite disjoint sets `S` (marks, non-empty) and `F` (forbidden cells) of `Z^3`, call a
finite set `C` *admissible* if `S ⊆ C`, `C ∩ F = ∅` and every connected component of `C`
contains a mark. Put `A(S,F) = sum over admissible C of x^|C|`. Inequalities between these
series are meant coefficient by coefficient.

**Lemma 1.** If `F' ⊆ F` then `A(S,F) <= A(S,F')`. If `g` is an isometry of `Z^3`, then
`A(gS,gF) = A(S,F)`. Both are immediate.

**Lemma 2 (deletion).** Let `p ∈ S` and let `U` be the neighbours of `p` outside `S ∪ F`.
Then

    A(S,F) = x * sum over E ⊆ U of A((S - p) ∪ E, F ∪ {p} ∪ (U - E)).

*Proof.* Take `C` admissible, `E = C ∩ U` and `C' = C - p`. A component of `C'` that came
from the component of `p` contains a neighbour of `p` in `C`; such a neighbour is a mark
of `S - p` or lies in `E`. So `C'` is admissible for the pair on the right. Conversely, for
`C'` admissible there, `C' ∪ {p}` is admissible for `(S,F)` with `C ∩ U = E`, because each
element of `E` is adjacent to `p`. For `(S - p) ∪ E` empty the series is `1`. ∎

**Lemma 3 (dead marks).** Let `D ⊆ T` be marks all of whose neighbours lie in `T ∪ F`.
Then `A(T,F) = x^|D| * A(T - D, F ∪ D)`.

*Proof.* `C -> C - D`. Let `c ∈ C - D` and take a path in `C` from `c` to a mark. If it
meets `D`, the cell just before the first such meeting is a neighbour in `C` of a cell of
`D`, hence a mark outside `D`. So every component of `C - D` contains a mark of `T - D`.
The inverse map is `C' -> C' ∪ D`. ∎

**Lemma 4 (product).** Split the marks `T` into groups `g_1, ..., g_m`. Let `N` be the set
of neighbours of `T` outside `T ∪ F`, split into `N_1, ..., N_m` with every cell of `N_j`
adjacent to `g_j`. Put `F_j = F ∪ (T - g_j) ∪ (N - N_j)`. Then
`A(T,F) <= A(g_1,F_1) * ... * A(g_m,F_m)`.

*Proof.* For `C` admissible, give label `j` to the cells of `g_j ∪ (C ∩ N_j)`, then extend
the labels to all of `C` by a breadth-first search inside `C` from these cells (a new cell
takes the label of its parent). Every component of `C` contains a mark, so every cell gets
one label. Let `C_j` be the cells labelled `j`. Each component of `C_j` reaches `g_j` along
the search tree (a cell of `N_j` is adjacent to `g_j`), and `C_j` avoids `F`, the marks of
other groups and the sets `N_i`, `i != j`. So `C_j` is admissible for `(g_j,F_j)`. The `C_j`
partition `C`, hence the map is injective and preserves total size. ∎

### The finite system

A *state* is a pair (marks, forbidden cells). For each state `s` the program applies
Lemma 2 at one mark, then Lemma 3 until no mark is dead, then Lemma 4 (sometimes with one
group). Each factor `A(g,F')` is then bounded by the series of a state `(gg + v, H)`, where
`g` is a symmetry of the cube, `v` a translation and `H ⊆ gF' + v` (Lemma 1). The state set
is the breadth-first closure from the root. The result is, for every state,

    A_s <= Phi_x(A)_s = sum over terms of m * x^d * product of A_c,

with `d >= 1` (the pivot is always deleted) and `m` the multiplicity of equal terms.

Which pivot, which grouping and how much of `F'` a state keeps are free choices: every
choice satisfies the lemmas. The base85 blocks in `run.py` are 32-bit hashes that steer
these choices (`ALLOWED` and `EXTRA_B85`: keep a further shell of forbidden cells; `MERGES`: do not split
this group). They were found offline by repeatedly refining the states that carry the most
weight. Wrong or colliding hashes could only weaken the bound, never invalidate it.

**Lemma 5.** If `y >= 0` is finite with `Phi_x(y) <= y` for some `x > 0`, then
`A_s(x) <= y_s` for every state.

*Proof.* Let `A_s^(N)` be the sum of the terms of degree at most `N`; `A_s^(0) = 0 <= y_s`
since a state has a mark. Because `d >= 1` and all coefficients are non-negative,
`A_s^(N) <= Phi_x(A^(N-1))_s <= Phi_x(y)_s <= y_s`. ∎

**Conclusion.** The root state is obtained from `({0}, F_0)`, where `F_0` consists of cells
lexicographically below the origin. Admissible sets for `({0}, all cells below 0)` are the
polycubes translated so that their smallest cell is the origin, so by Lemma 1
`sum A_3(n) x^n <= A_root(x) <= y_root`. Hence `A_3(n) <= y_root * x^(-n)` and
`lambda_3 <= 1/x`.

`run.py` computes `y` in floating point at a slightly larger `x` (only a proposal), rounds
it up to `Y / 2^52`, and then checks `Phi_x(y) <= y` at `x = 10000/87969` for **every** state in
Python integers.

### Representation of cells

Cell sets are bit masks of a `15 x 15 x 15` window (`|coordinate| <= 7`). The only point
needing care is that a shift must not invent a forbidden cell by wrapping around.

* Before a child is translated, the program checks that its cells have `|c| <= 5` and its
  smallest mark `|c| <= 4`. After translation true coordinates are at most 9. A cell that
  leaves the window wraps with some coordinate of absolute value at least 6, while `F` is
  only read through masks lying within `|c| <= 5`. Bits shifted below zero are dropped,
  which only forgets forbidden cells.
* In the canonical frame a retained cell is `s(f - m)`, with `s` a symmetry and `m` a mark
  of the group. `f` lies in a ball of squared radius at most 17 (4 per coordinate) around a
  mark `b`, and marks of one group differ by at most 3 per coordinate (groups have `L1`
  diameter at most 3). So `|coordinate| <= 7` and nothing wraps.

## Lower bound from the renewal polynomial

Let A(u) be the series with constant 1 and coefficient A3(n+1) on u^n. The Rands–Welsh site decomposition gives nonnegative coefficients for P(u)=1−1/A(u). See [Whittington and Soteros, Lattice Animals, §3](https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/19-sgw.pdf#page=5) for site concatenation by a shared vertex and [the source lower-bound proof](https://github.com/lefttosolve2/open-math-agents/pull/236604) for the cubic-lattice version. For every positive u strictly below the radius of A, the degree-21 truncation P21(u) is bounded above by P(u)<1. Consequently the positive root of P21(u)=1 is at or beyond the radius of A. A candidate lower bound L passes when P21(1/L)≥1. Clearing denominators makes this an exact integer-polynomial comparison.

The verifier uses the [OEIS A001931 fixed-polycube counts](https://oeis.org/A001931) through size 22, attributed to Luther–Mertens through size 19, Dodds at size 20, and Thompson at sizes 21–22. It recounts sizes 1–6 to check the convention, derives the 21 nonnegative coefficients, and compares the polynomial for an eleven-place rational lower endpoint. Acceptance of the larger input counts is part of the mathematical review.

## Reproduction

Run `python3.12 -I -B run.py` with NumPy. The proposer starts at looser upper endpoints and warm-starts each fixed-point solve with the preceding iterate. The proposed 8.7968 solve in job 723 did not converge. The exact check at 8.7969 passed for all states. Cases the proposer cannot find give no mathematical nonexistence claim. The lower renewal calculation and input counts are unchanged.

The regeneration, continuation and network-isolated rational verification ran on compute-01. Codex prepared the adaptation and checked the geometry and arithmetic against the pinned source.
