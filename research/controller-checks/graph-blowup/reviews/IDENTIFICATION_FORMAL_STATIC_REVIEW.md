# Independent static review of identification and the outer walk theorem

**Verdict: PASS for both appends and their full-type guards.** No source
edit was requested. This is a mathematical, interface, and static API
review; actual Lean compilation remains pending.

## Exact reviewed files

| Append or guard | SHA256 |
| --- | --- |
| Identification extension | `09623dd143d6e43fde2c5015176ed2344411ff9c854e3b22afdb20d319409d37` |
| Six identification guards | `e653e9675b5939a49c1712531c028040a3a09d5d7fcaf81f88447a302ace5350` |
| Outer minimum-order extension | `8659053c5825140f36d17eedd271f7ec53251751fd5be8dc002324f6559b6a3f` |
| Outer full-type guard | `c2e5f4dfb99622279e20239eaa886b265a82f4908a27f709106f58dcba02af22` |

## Identification implementation

The retained subtype excludes `y`. Its adjacency relation is precisely
the original edge relation plus the two orientations of an edge inherited
from `y` at the representative `x`. The three-disjunct symmetry proof
is correctly oriented. In each added diagonal case, the nonedge
hypothesis supplies the needed contradiction. No loop is silently
discarded from an original adjacent pair.

The map sends `y` to `x` and fixes every other vertex. Its surjectivity
proof uses each retained vertex as its own preimage. The edge-preservation
proof covers both endpoints equal to `y`, either single endpoint equal
to `y`, and neither endpoint equal to `y`. The first case is impossible
by original looplessness; the other cases select the correct disjunct.

For triangle freeness, adjacency away from `x` is original adjacency.
The centered-triangle helper excludes equality with `x` using quotient
looplessness, so the edge between the other two vertices is original.
The four possible origins of the two center edges then produce either
an original triangle or the forbidden three-edge walk, with the correct
edge reversal in the mixed second case. The final triangle proof
handles each possible position of `x`, and the case where it is absent.

Colorability pullback composes a coloring with the adjacency-preserving
map. It makes no finiteness or positive-palette assumption. The wrapper
has exactly the agreed type:

```lean
exists_identification_graph_of_no_three_walk
  G x y hxy hnonadj htriangle hno :
  ∃ D : SimpleGraph {z : V // z ≠ y},
    D.CliqueFree 3 ∧ ∀ k : ℕ, D.Colorable k → G.Colorable k
```

All six guards reproduce their corresponding full theorem types and
reference the exact root-qualified declaration.

## Outer minimum-order implementation

`nonadjacent_three_edge_walk_of_order_minimality` assumes the precise
global minimum-vertex-count condition audited in `MATHEMATICAL_REVIEW.md`.
It does not substitute the earlier graph-plus-cover cost predicate.

Its negated existential matches the wrapper argument exactly. The
returned retained subtype has strictly smaller cardinality because
it omits `y`. The proof relabels the returned graph onto `Fin n`, moves
triangle freeness in the correct direction through the inverse
isomorphism, applies the all-smaller-graphs premise, and moves the
coloring back through the same isomorphism. Applying the wrapper's
pullback contradicts `G` being non-`k`-colorable.

The local pinned Mathlib `Maps.lean`, `Clique.lean`, and `Vertex.lean`
were checked for the `overFinIso`, `CliqueFree.comap`, and
`colorable_congr` orientations. The exact cardinality argument and
relabeling pattern also occur in the materialized
`deletion_colorable_of_order_minimality` source at SHA256
`d2f938656c0f4f355a9ca512c64949e9e5011037b76790ee746f0d485e288282`.
That source pattern is supporting API evidence; this review does not
replace the upcoming compiler check.

The outer named guard preserves every type, instance, palette and
minimality quantifier, both endpoint premises, and all three edge
conjuncts. Arbitrary natural `k`, including zero, remains in scope.

No remote write, Lean run, or pending-bundle edit was made for this
review. The later five-cycle corollary is a separate append and is
outside the exact file identities listed above.
