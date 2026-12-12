# 6.79 <= lambda_3 <= 8.8

`lambda_3 = lim A_3(n)^(1/n)`, where `A_3(n)` counts fixed face-connected polycubes of
`n` cells. `run.py` checks both ends with exact integer arithmetic and uses no published
counts or cited bounds.

* Upper end `44/5 = 8.8` (Barequet and Shalah, arXiv:1906.11447, prove 9.3835).
* Lower end `679/100 = 6.79` (Klarner's identity with the listed `A_3(22)` gives 6.5542).

Run: `python -I run.py`, about 3 minutes on one desktop core and 350 MB of memory.
Progress goes to stderr; the last stdout line is the interval.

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
choice satisfies the lemmas. The two base85 blocks in `run.py` are 32-bit hashes that steer
these choices (`ALLOWED`: keep a further shell of forbidden cells; `MERGES`: do not split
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
it up to `Y / 2^52`, and then checks `Phi_x(y) <= y` at `x = 5/44` for **every** state in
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

## Part L: lower bound

Let `Z` be the graph on the integers with `t ~ t±1, t±a, t±b` (`a = 12`, `b = 16`, a twisted
cylinder, as in Barequet, Rote and Shalah), and `A_Z(n)` the number of connected `n`-sets up
to translation.

**Lemma 6.** `A_Z(n) <= A_3(n)`.

*Proof.* The map `pi(i,j,k) = i + a j + b k` sends neighbours to neighbours. For a connected
set `S` of `Z` take its breadth-first spanning tree from `min S` (fixed neighbour order) and
lift each edge to the corresponding unit step in `Z^3`. This gives a polycube mapped by `pi`
bijectively onto `S`. If the lifts of `S` and `S'` are translates by `v`, then
`S' = S + pi(v)`, so `S` and `S'` are equal up to translation. ∎

**Transfer automaton.** Sites `0, 1, 2, ...` are decided in turn, starting with site 0
occupied. The state is the word of the last `b` sites, with a component label on each
occupied one. A new site can only touch earlier sites `t-1, t-a, t-b`, all inside the word,
so the labels are exactly the components of the occupied set. A move that makes a component
leave the word for good goes to the sink. `E` and `B` give the successor after a vacant or
occupied site.

**Lemma 7.** If `V >= 0`, `V[sink] = 0`, `V[seed] > 0` and `V <= (E + z B) V`, that is
`V[w] <= V[E w] + z V[B w]` for all `w`, then `lambda_3 >= 1/z`.

*Proof.* Iterating, `V[seed] <= sum over paths of length m of z^(ones) V[end]`. Paths through
the sink contribute 0, so the sum `P_m(z)` of `z^(ones)` over legal paths of length `m` is at
least `V[seed] / max V > 0`. After a legal path, occupy the next `b` sites. Every component
has a site `t` in the word, adjacent to `t + b` in that block, and the block is connected,
so the result is a connected set with minimum 0, maximum `m + b` and size `1 + ones + b`.
Different `(m, path)` give different sets. Hence
`sum A_Z(n) z^n >= sum over m of z^(1+b) P_m(z) = infinity`, so
`limsup A_Z(n)^(1/n) >= 1/z`. Apply Lemma 6. ∎

`run.py` builds all 882,689 states, forms an integer vector `V` and checks the inequality
exactly at every state with `z = 100/679`.

## Related work

Klarner and Rivest (1973) and Barequet and Shalah (arXiv:1906.11447) bound animals from
above through local neighbourhoods ("twigs"). V. H. Bui (arXiv:2511.00461) uses systems of
convolution-type recurrences with forbidden cells for polyominoes; Part U is a larger,
computer-generated system of that kind in three dimensions.
