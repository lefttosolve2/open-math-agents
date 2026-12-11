# Growth constant of polyhexes: certified interval [4.8049, 5.9]

`run.py` certifies

    48049/10000 <= lambda_H <= 59/10 = 5.9,

where `H(n)` is the number of fixed polyhexes with `n` cells (OEIS
A001207: 1, 3, 11, 44, 186, 814, 3652, 16689, ...) and
`lambda_H = lim H(n)^(1/n)`.  The lower end is the refereed bound of
Voege & Guttmann (2003).  The upper end 5.9 is below the 2003 upper
bound 5.9047, and is proved by the exact computation in `run.py`,
explained here.  (Hernandez (2026) reports the still stronger upper
bound 5.4855 by a related but different construction; see the
citations and NOTES.md.  This package is an independent construction
and does not use that work's code or certificates.)

## The encoding: a breadth-first-search tree for each polyhex

Cells are sites of the triangular lattice, in axial coordinates
`(a, b)` with neighbours `(+-1,0), (0,+-1), (1,-1), (-1,1)`.
Let `h(a,b) = a + 3b`; `h` takes the six distinct values
-3,-2,-1,1,2,3 on the neighbours of a cell.

For a polyhex `P`, let `r` be its `h`-minimal cell (break ties by
smallest `b`, then smallest `a`; only `h`-minimality is used below).
Grow a breadth-first-search (BFS) spanning tree of `P` from `r`:
nodes are processed in FIFO order, and when a node `x` is processed
its six neighbours are tested in a fixed order (at the root: by
increasing `h`; at any other node: counter-clockwise starting just
after the parent direction).  Undiscovered neighbours become children
of `x`.  This tree is uniquely determined by `P`, so each polyhex
(up to translation, root at the origin) has exactly one such tree;
in particular `H(n)` is at most the number of abstract trees the
grammar below generates.

## The grammar: states are radius-4 blocked patterns

A *state* of a node `x` is a pair `(pi, S)` where `pi` is the
direction from `x` to its parent and `S` is a set of cells within
hexagonal distance `R = 4` of `x` that are *blocked* for `x`'s
subtree: cells that certainly contain no node of the subtree (they
are empty in `P`, or occupied by nodes outside the subtree).  Only
*forced* blocked cells are put in `S` (see below), so the true state
of every node contains its grammar state; since enlarging `S` only
shrinks the counts (monotonicity, checked inductively), using the
forced pattern can only over-count.  States are normalised by
rotating so `pi = (-1, 0)`; the construction is covariant under
lattice rotations, so this is exact.  The closure has **32,024
states** (one root state and 32,023 rotation classes).

*Productions.*  The children of `x` in the BFS tree are neighbours
of `x` that are in `P` and undiscovered when `x` is processed; a
blocked neighbour is empty or already discovered, so the child
directions form a subset of the unblocked neighbour directions.
Unlike depth-first search, BFS siblings may lie in adjacent
directions, so *every* subset is allowed.  A production is such a
subset, with one child state per chosen direction.

*Transition (forced pattern of a child).*  For child `y = x + e`
with sibling set `I`, the following cells are certainly blocked for
`y`'s subtree, and exactly these forced cells (shifted into `y`'s
frame, intersected with the radius-4 disk) form `y`'s pattern:
  1. every blocked cell of `x` (a cell outside `x`'s subtree is
     outside `y`'s subtree);
  2. the parent cell `x` itself;
  3. *every* neighbour cell of `x`: when `y` is processed, `x` has
     long been processed, and each neighbour of `x` is by then empty,
     already discovered, or a child of `x` -- never a node of `y`'s
     subtree;
  4. every neighbour cell of an *earlier-tested sibling* `s` of `y`
     (a child of `x` tested before `e`): siblings are enqueued in
     testing order, so `s` is processed before `y`, and during `s`'s
     processing all its neighbours are tested, hence are empty or
     already discovered -- never in `y`'s subtree.
Cells not forced by 1-4 (e.g. neighbours of later siblings, or of
cousins) are simply not blocked in the grammar: a weakening, hence
sound.

Let `B_i(n)` be the number of abstract subtrees of size `n` generated
from state `i`.  Then `B_i(1) = 1` and, writing `P_i` for the
production polynomial of state `i` (sum over productions of the
product of the child variables),

    B_i  =  x * P_i(B)        (equality for the grammar counts),

and the encoding argument gives `H(n) <= B_root(n)` for all `n`.
`run.py` checks `B_root(n) >= H(n)` explicitly for `n = 1..8` in
exact integer arithmetic (it gets 1, 3, 11, 45, 195, 882, 4127,
19847 against `H(n) = 1, 3, 11, 44, 186, 814, 3652, 16689`).

## Why a supersolution bounds lambda_H

This is Bui's certification method for recurrences with nonnegative
coefficients.  Suppose `lambda > 0` and positive rationals `v_i`
satisfy, for every state `i`,

    P_i(v) <= lambda * v_i        and        v_i >= 1/lambda.

Claim: `B_i(n) <= v_i * lambda^n` for all `n >= 1`.  Induction on
`n`: `n = 1` is the second condition.  For `n >= 2`, expand the
recurrence and apply the induction hypothesis to each child subtree
(sizes `m_j >= 1` summing to `n - 1`):

    B_i(n) = sum_{t != ()} sum_{m_1+...+m_k = n-1} prod_j B_j(m_j)
           <= sum_{t != ()} prod_j (v_j lambda^{m_j})
           = lambda^{n-1} * sum_{t != ()} prod_j v_j
           <= lambda^{n-1} * P_i(v) <= lambda^n * v_i.

Hence `H(n) <= B_root(n) <= v_root * lambda^n`, and taking `n`-th
roots and `n -> infinity` gives `lambda_H <= lambda`.

## The certificate and its exact verification

`run.py` embeds the supersolution as integers `A_i` with
`v_i = A_i / 10^6` (32,024 values, keyed by the bitmask of each
state's blocked pattern over the radius-4 disk), at
`lambda = 59/10`.  It rebuilds the whole grammar from the rules
above, then verifies, for every state, the inequality
`P_i(v) <= lambda * v_i` and `v_i >= 1/lambda`.  The verification is
exact: multiplying the rational inequality by `10^30 * 10`
(productions have at most 6 factors, so `DEN^6` with `DEN = 10^6`
clears all denominators) turns it into an inequality between
integers, which is checked in integer arithmetic -- no floating
point anywhere in `run.py`, no rounding, no error terms.  The
interval printed is therefore a proved enclosure, conditional only
on the encoding argument above.

## Error analysis

There are no numerical errors to bound: the certificate is a finite
set of exact rational inequalities, all verified.  The only
approximation in the whole argument is the deliberate
over-approximation of the set of BFS trees by the grammar
(Sections above), which goes in the safe direction.  The lower end
48049/10000 is quoted from Voege & Guttmann (2003), as the problem
statement permits.

## References

* M. Voege and A. J. Guttmann, *On the number of hexagonal
  polyominoes*, Theoret. Comput. Sci. 307 (2003) 433-453.
  (Bounds 4.8049 <= lambda_H <= 5.9047.)
* V. Bui, *A convolutional approach to bounding the number of
  polyominoes*, arXiv:2511.00461.  (Recurrences with nonnegative
  coefficients certified by a rational supersolution.)
* J. Hernandez, *An improved upper bound on the growth constant of
  polyhexes*, Zenodo, 2026-12-05, DOI 10.5281/zenodo.24859838.
  (Depth-first-search-tree grammar; R = 2 gives 5.6859, R = 3 gives
  5.4855.  The present package follows the same high-level idea --
  finite local memory around each tree node plus a supersolution
  certificate -- but uses a breadth-first-search tree and radius 4,
  and was developed independently; no code or certificate data was
  taken from that work.)
* OEIS A001207 (exact counts H(n)).
