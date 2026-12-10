# Growth constant of polycubes: certified interval [6.3795, 9.1655]

`run.py` certifies

    12759/2000 <= lambda_3 <= 18331/2000 = 9.1655,

where `A_3(n)` is the number of fixed polycubes with `n` cells (OEIS
A001931: 1, 3, 15, 86, 534, 3481, 23562, ...) and
`lambda_3 = lim A_3(n)^(1/n)`.  The upper end 9.1655 is below the
previously best proved upper bound 9.3835 (Barequet and Shalah 2022,
iterated twig method), and is proved by the exact computation in
`run.py`, explained here.  The lower end is the refereed bound stated by
Barequet and Shalah (2022), from Klarner's identity and the count
`A_3(19) = 651459315795897` of Luther and Mertens (indeed
`6.3795^19 <= 3 * A_3(19)` in exact arithmetic).

Cells are sites of the simple cubic lattice `Z^3` with face adjacency.

## The encoding: a breadth-first-search tree for each animal

For a polycube `P`, take its lexicographically smallest cell
(lexicographic order is translation invariant) and translate so that cell
is the origin.  This injects fixed polycubes of size `n` into animals
rooted at the origin. Grow a breadth-first-search (BFS) spanning tree from the root:
nodes are processed in FIFO order, and when a node `x` is processed its
neighbours are tested in the fixed order given by `neighbours()` in
`run.py`.  Undiscovered neighbours in the animal become children of `x`.
This tree is uniquely determined by the animal, so the animal count is at
most the number of abstract trees the grammar below generates from the single root state (nothing blocked).

## The grammar: states are radius-3 blocked patterns

A *state* of a node `x` is its type together with a set `S` of cells
within graph distance `R = 3` of `x` that are *blocked* for `x`'s
subtree: cells that certainly contain no node of the subtree (empty, or
occupied outside the subtree).  Only the forced cells listed below are
put in `S`; remembering fewer blocked cells can only allow more abstract
trees, so this is sound.  The closure has **8,301 states** and 81,064
productions.

*Productions.*  The children of `x` are neighbours in the animal that are
undiscovered when `x` is processed; a blocked neighbour is empty or
already discovered, so the child set is a subset of the unblocked
neighbours.  Every subset is allowed (BFS siblings may be adjacent).

*Transition (forced pattern of a child).*  For child `y` with sibling set
`I` (in testing order), the following are certainly blocked for `y`'s
subtree, and exactly these forced cells (shifted into `y`'s frame,
intersected with the radius-3 disk) form `y`'s pattern:
  1. every blocked cell of `x` (outside `x`'s subtree implies outside
     `y`'s subtree);
  2. the parent cell `x` itself;
  3. *every* neighbour cell of `x`: when `y` is processed, `x` has long
     been processed, and each neighbour of `x` is by then empty, already
     discovered, or a child of `x` -- never a node of `y`'s subtree;
  4. every neighbour cell of an *earlier-tested sibling* `s` of `y`:
     siblings are enqueued in testing order, so `s` is processed before
     `y`, and during `s`'s processing all its neighbours are tested,
     hence are empty or already discovered -- never in `y`'s subtree.
Cells not forced by 1-4 (e.g. neighbours of later siblings or of cousins)
are simply not blocked in the grammar: a weakening, hence sound.

Let `B_i(n)` be the number of abstract subtrees of size `n` generated from
state `i`, and `P_i` the production polynomial of state `i` (sum over
productions of the product of the child variables; the empty production
contributes 1).  The encoding gives `A_3(n) <= B_root(n)` for all `n`.  `run.py` also checks
this domination explicitly for small `n` against the known counts in exact
integer arithmetic (grammar counts 1, 6, 45, 344, 2670, 21006, 167354 against `A_3(n) = 1, 3, 15, 86, 534, 3481, 23562` for `n = 1..7`).

## Why a supersolution bounds the growth constant

This is Bui's certification method for recurrences with nonnegative
coefficients.  Suppose `lambda > 0` and positive rationals `v_i` satisfy,
for every state `i`,

    P_i(v) <= lambda * v_i        and        v_i >= 1/lambda.

Claim: `B_i(n) <= v_i * lambda^n` for all `n >= 1`.  Induction on `n`:
`n = 1` is the second condition.  For `n >= 2`, expand the recurrence and
apply the induction hypothesis to each child subtree (sizes `m_j >= 1`
summing to `n - 1`):

    B_i(n) = sum over nonempty productions, sum over m_1+...+m_k = n-1
                 of prod_j B_j(m_j)
           <= lambda^(n-1) * P_i(v) <= lambda^n * v_i.

Hence `A_3(n) <= v_root * lambda^n`, and taking `n`-th roots gives the claimed upper bound.

## The certificate and its exact verification

`run.py` embeds the supersolution as integers `A_i` with
`v_i = A_i / 10^6` (8,301 values, in the deterministic state order produced
by rebuilding the grammar, pinned by a SHA-256 of the canonical state
list), at `lambda = 18331/2000 = 9.1655`.  It rebuilds the whole grammar from the rules
above, then verifies, for every state, `P_i(v) <= lambda * v_i` and
`v_i >= 1/lambda` in exact integer arithmetic (denominators cleared by
`DEN^MAXCHILD`).  No floating point anywhere in `run.py`, no rounding, no
error terms.  The certificate was *found* in development by floating-point
fixed-point iteration at a lambda slightly below the certified value and
rounding each component up to a multiple of `10^-6`; nothing about that
search is trusted by the checker.

## Error analysis

There are no numerical errors to bound: the certificate is a finite set of
exact rational inequalities, all verified.  The only approximation in the
whole argument is the deliberate over-approximation of the set of BFS trees
by the grammar, which goes in the safe direction.  The lower end 12759/2000 = 6.3795 is quoted from Barequet and Shalah (2022), as the problem statement permits; newer unrefereed OEIS counts would raise it, but the refereed value is used here.

## References

* G. Barequet and M. Shalah, *Improved upper bounds on the growth
  constants of polyominoes and polycubes*, Algorithmica 84 (2022)
  3559-3586, arXiv:1906.11447.  (Upper bound 9.3835; refereed lower
  bound 6.3795 via Luther and Mertens' count A_3(19).)
* V. Bui, *A convolutional approach to bounding the number of
  polyominoes*, arXiv:2511.00461.  (Recurrences with nonnegative
  coefficients certified by a rational supersolution.)
* OEIS A001931 (exact counts A_3(n)).

The construction is the breadth-first-search analogue of the local-memory
grammar method; it was developed independently for this submission and
uses no code or certificate data from the works above.
