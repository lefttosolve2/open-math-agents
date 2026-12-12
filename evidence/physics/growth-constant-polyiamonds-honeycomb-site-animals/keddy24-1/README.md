# Growth constant of polyiamonds: certified interval [2.8578, 3.4605]

`run.py` certifies

    14289/5000 <= lambda_T <= 6921/2000 = 3.4605,

where `T(n)` is the number of fixed polyiamonds with `n` cells (OEIS
A001420: 2, 3, 6, 14, 36, 94, 250, 675, ...) and
`lambda_T = lim T(n)^(1/n)`.  The upper end 3.4605 is below the previously
best proved upper bound `1 + 2z + 3z^2 = 3.6107186...` (`2z^3 + z^2 = 1`,
Bui 2025, a hand proof; Barequet, Rote and Shalah 2019 had 3.6108 by
computer), and is proved by the exact computation in `run.py`, explained
here.  The lower end is the refereed bound of Bui (2023).

Cells are sites of the honeycomb lattice: `A(a,b) = (a,b,0)` joined to
`B(a,b), B(a-1,b), B(a,b-1)`, and `B(a,b) = (a,b,1)` joined to
`A(a,b), A(a+1,b), A(a,b+1)`.

## The encoding: a breadth-first-search tree for each animal

For a polyiamond `P`, take its lexicographically smallest cell
`(a,b,s)` (lexicographic order is translation invariant, and translations
of the honeycomb lattice preserve the sublattice `s`), and translate so
that cell is `(0,0,s)`.  This injects fixed polyiamonds of size `n` into
the disjoint union of animals rooted at `(0,0,0)` and at `(0,0,1)`. Grow a breadth-first-search (BFS) spanning tree from the root:
nodes are processed in FIFO order, and when a node `x` is processed its
neighbours are tested in the fixed order given by `neighbours()` in
`run.py`.  Undiscovered neighbours in the animal become children of `x`.
This tree is uniquely determined by the animal, so the animal count is at
most the number of abstract trees the grammar below generates from the two root states (one per sublattice, nothing blocked).

## The grammar: states are radius-6 blocked patterns

A *state* of a node `x` is its type together with a set `S` of cells
within graph distance `R = 6` of `x` that are *blocked* for `x`'s
subtree: cells that certainly contain no node of the subtree (empty, or
occupied outside the subtree).  Only the forced cells listed below are
put in `S`; remembering fewer blocked cells can only allow more abstract
trees, so this is sound.  The closure has **20,836 states** and 69,426
productions.

*Productions.*  The children of `x` are neighbours in the animal that are
undiscovered when `x` is processed; a blocked neighbour is empty or
already discovered, so the child set is a subset of the unblocked
neighbours.  Every subset is allowed (BFS siblings may be adjacent).

*Transition (forced pattern of a child).*  For child `y` with sibling set
`I` (in testing order), the following are certainly blocked for `y`'s
subtree, and exactly these forced cells (shifted into `y`'s frame,
intersected with the radius-6 disk) form `y`'s pattern:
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
contributes 1).  The encoding gives `T(n) <= B_root0(n) + B_root1(n)` for all `n`.  `run.py` also checks
this domination explicitly for small `n` against the known counts in exact
integer arithmetic (grammar root-sum counts 2, 6, 18, 56, 180, 576, 1846, 5934 against `T(n) = 2, 3, 6, 14, 36, 94, 250, 675` for `n = 1..8`; per root the grammar counts 1, 3, 9, 28, 90, 288, 923, 2967 dominate the true rooted counts 1, 3, 9, 28, 90, 282, 875, 2700 found by independent brute-force enumeration in development).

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

Hence `T(n) <= (v_root0 + v_root1) * lambda^n`, and taking `n`-th roots gives the claimed upper bound.

## The certificate and its exact verification

`run.py` embeds the supersolution as integers `A_i` with
`v_i = A_i / 10^6` (20,836 values, in the deterministic state order produced
by rebuilding the grammar, pinned by a SHA-256 of the canonical state
list), at `lambda = 6921/2000 = 3.4605`.  It rebuilds the whole grammar from the rules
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
by the grammar, which goes in the safe direction.  The lower end 14289/5000 = 2.8578 is quoted from Bui (2023), as the problem statement permits.

## References

* V. Bui, *The number of polyiamonds is supermultiplicative*, Electron. J.
  Combin. 30(4) (2023) P4.38, arXiv:2304.10077.  (Lower bound 2.8578.)
* V. Bui, *A short proof of an upper bound on the growth constant of
  polyiamonds*, arXiv:2510.06806 (2025).  (Upper bound 3.6107186...)
* G. Barequet, G. Rote and M. Shalah, *An improved upper bound on the
  growth constant of polyiamonds*, EuroComb 2019.  (Upper bound 3.6108.)
* V. Bui, *A convolutional approach to bounding the number of
  polyominoes*, arXiv:2511.00461.  (Recurrences with nonnegative
  coefficients certified by a rational supersolution.)
* OEIS A001420 (exact counts T(n)).

The construction is the breadth-first-search analogue of the local-memory
grammar method; it was developed independently for this submission and
uses no code or certificate data from the works above.
