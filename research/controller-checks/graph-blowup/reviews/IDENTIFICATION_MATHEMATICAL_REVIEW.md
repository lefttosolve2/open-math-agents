# Independent audit: identification in a minimum-order triangle-free graph

**Verdict: PASS for the proposed mathematical theorem.** The two stated
ordinary corollaries also follow with the path qualification below. This
review supplies an argument, not a kernel-check result or a novelty claim.

## Exact hypothesis and conclusion

Let `G` be a finite simple triangle-free graph, let `N = |V(G)|`, and let
`k` be any natural number. Assume:

1. `G` is not `k`-colorable.
2. For every `n < N` and every triangle-free graph `H` on `Fin n`, `H` is
   `k`-colorable.

Then for every pair of vertices `x ≠ y` with no edge between them, there
exist vertices `a,b` such that

\[
x\sim a,\qquad a\sim b,\qquad b\sim y.
\]

The quantification over `Fin n` is enough: every finite quotient graph
can be relabeled by a bijection with `Fin` of its cardinality. Triangle
freeness and colorability are preserved by that relabeling.

## Identification argument

Suppose the displayed three-edge walk does not exist. Identify `x` and
`y` into one vertex `z`, keep every other vertex, and put an edge between
two quotient vertices whenever an original edge joins their fibers.
There are exactly `N-1` vertices. The quotient has no loops: its only
fiber of size greater than one is `{x,y}`, and `x,y` are nonadjacent.

The quotient has no triangle. A triangle avoiding `z` would already
be a triangle in `G`. For a triangle `z-a-b-z`, the edge `a-b` is an
original edge, and each of the other two edges comes from adjacency
to `x` or `y`. There are four cases:

| Lift of `z-a` | Lift of `b-z` | Contradiction |
| --- | --- | --- |
| `x-a` | `b-x` | Original triangle `x-a-b-x` |
| `y-a` | `b-y` | Original triangle `y-a-b-y` |
| `x-a` | `b-y` | Forbidden walk `x-a-b-y` |
| `y-a` | `b-x` | Forbidden walk `x-b-a-y`, using symmetry |

Thus the smaller quotient is triangle-free. The minimality hypothesis
gives it a proper `k`-coloring. The quotient map preserves every original
edge, so composition gives a proper `k`-coloring of `G`, a contradiction.

This last step needs only a graph homomorphism from `G` to the quotient.
It does not require an exact comap identity, equality of neighborhoods,
or preservation of a color-cover family.

For an implementation without an abstract quotient, use the retained
vertex set `V \ {y}`, send `y` to `x`, fix every other vertex, and define
adjacency between retained vertices `u,v` by

\[
G(u,v)\;\lor\;(u=x\land G(y,v))\;\lor\;(v=x\land G(u,y)).
\]

The same four cases prove triangle freeness under the absent-walk
hypothesis. The nonedge assumption supplies looplessness.

## Edge cases and strength of minimality

No assumption `k > 0` is needed. A coloring of the quotient always
pulls back, including when the palette is empty. The premises rule out
an empty `G`, since the empty graph is colorable with every palette.

For `k=0`, the only possible minimum-order example is the one-vertex
graph: any larger order would have a smaller triangle-free one-vertex
graph that is not zero-colorable. For `k=1`, the minimum-order example
is a single edge. In both cases the clause concerning distinct
nonadjacent vertices is vacuous.

Distinctness is essential: allowing `x=y` would request a closed walk
of length three in a triangle-free graph. The one-vertex example with
`k=0` already refutes that altered statement.

The hypothesis is **global minimum vertex count** among triangle-free
graphs that are not `k`-colorable. It is equivalent to global minimum
vertex count among triangle-free graphs of chromatic number exactly
`k+1`:

- Under the stated hypothesis, deleting any one vertex gives a
  `k`-colorable graph. Reinsert the vertex with a fresh color to obtain
  a `(k+1)`-coloring; non-`k`-colorability gives equality.
- Conversely, any smaller finite graph that is not `k`-colorable has
  an induced subgraph of chromatic number exactly `k+1`. Choose an
  inclusion-minimal non-`k`-colorable vertex set; deleting a vertex
  permits `k` colors, and restoring it requires at most one extra
  color. Triangle freeness is inherited. This contradicts minimum
  order among graphs of exact chromatic number `k+1`.

The index shift matters: for a minimum-order graph of chromatic number
exactly `q`, the relevant forbidden palette has size `q-1`.

Mere vertex-criticality is insufficient. The fixed graph `C9` is
triangle-free and three-chromatic, and every proper induced subgraph
is a union of paths and hence two-colorable. Nevertheless it has
diameter four and no five-cycle. It is not globally minimum-order,
because `C5` is a smaller triangle-free three-chromatic graph.

The existing nineteen-helper bundle minimizes vertex count plus cover
count over feasible graph/cover pairs. That predicate does not directly
provide the new all-smaller-graphs colorability premise: a smaller
graph could require more cover sets. Keep the new vertex-count
minimality premise explicit unless an additional argument establishes
it in a particular application.

## Ordinary corollaries

**Diameter at most three.** Equal vertices have distance zero, adjacent
vertices have distance one, and every distinct nonadjacent pair has
the supplied walk of length three. Thus `G` is connected and its
diameter is at most three. This does not assert that nonadjacent pairs
have distance exactly three; in `C5` their distance is two.

**Every two-edge path lies on a five-cycle.** Let `x-z-y` be a two-edge
path, explicitly with `x ≠ y`. Triangle freeness implies that `x,y`
are nonadjacent. Take the supplied walk `x-a-b-y`. Its four vertices
are distinct: consecutive vertices differ by looplessness, while
`a=y` or `b=x` would give the forbidden edge `x-y`.

Also `z` cannot equal `a`, since then `z-b-y-z` would be a triangle;
and `z` cannot equal `b`, since then `x-a-z-x` would be a triangle.
Consequently

\[
x-z-y-b-a-x
\]

is a simple five-cycle containing the original path. No restriction
on `k` is necessary; the low-order examples simply have no two-edge
path with distinct endpoints.

An arbitrary backtracking walk `x-z-x` is not such a path and is not
covered by this corollary. For example, the single-edge graph meets
the `k=1` premises, has backtracking walks of length two, and has no
five-cycle.

No numerical search, Lean execution, remote write, or change to the
pending nineteen-helper bundle was made for this audit.
