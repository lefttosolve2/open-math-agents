# Nonadjacent vertex identification: implementation handoff

Status: **uncompiled candidate**, ready for the fixed hosted checker. No runtime was installed and no remote write or catalog claim was made.

`Source.lean` is standalone: it imports `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex` and contains `Extension.lean`. The extension can also be appended to an existing source with that import. `Guard.lean` supplies six named full-type guards, and `declaration_manifest.json` maps them to the source declarations. Exact byte counts and SHA256 values are in `SOURCE_AND_STATUS.json`.

## Construction and proof

For distinct nonadjacent vertices `x,y`, the retained type is `{z : V // z ≠ y}`. The identified graph has the literal adjacency relation

```text
G.Adj u.val v.val
  or (u.val = x and G.Adj y v.val)
  or (v.val = x and G.Adj u.val y).
```

Symmetry follows by reversing each original edge. Nonadjacency of `x,y` proves looplessness of the two added cases. The first named guard explicitly expands this adjacency formula.

`identificationMap` sends `y` to `x` and fixes every retained vertex. It is surjective and preserves every original edge. Consequently every finite-palette coloring of the identified graph pulls back, including the case `k = 0`.

For triangle-freeness, a triangle avoiding the merged representative consists entirely of original edges. In a triangle through the representative, the two incident edges can originate at `x` or `y`. If both originate at the same vertex, they form an original triangle. The two mixed cases give `x-a-b-y` or its reversal. Therefore an originally triangle-free graph with no such three-edge walk produces a triangle-free identified graph.

The final wrapper is exactly:

```text
exists_identification_graph_of_no_three_walk G x y hxy hnonadj htriangle hno
  : exists D : SimpleGraph {z : V // z ≠ y},
      D.CliqueFree 3 and forall k : Nat, D.Colorable k -> G.Colorable k
```

The separate outer theorem needs only this wrapper, finite cardinal decrease, relabeling onto `Fin n`, and the explicitly supplied smaller-order colorability hypothesis. It does not need to identify the quotient's exact chromatic number or prove any minimum is attained.

## Pinned API and scoped duplication check

The inspected dependency is Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Its [Maps.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Maps.lean) defines `SimpleGraph.map` for arbitrary functions with an unequal-image condition and supplies `map_adj'`. The explicit construction here exposes the required rewired-edge cases directly. The proof uses the already inspected `Coloring.mk`, `Coloring.valid`, `is3Clique_iff`, and `is3Clique_triple_iff` APIs.

Scoped searches of the same-repository w02 source copies and the accepted `Erdos1013.erdos_1013.parts.ii.R2.H1.lean` proof found no identification/quotient/merger/three-edge-walk construction. The previously read w02 development concerns color-cover extensions, criticality, and exact-minimum extraction. This is a scoped duplication check, not a claim of repository-wide or mathematical novelty.

Both complementary reviewers independently inspected extension SHA256 `09623dd143d6e43fde2c5015176ed2344411ff9c854e3b22afdb20d319409d37` and guard SHA256 `e653e9675b5939a49c1712531c028040a3a09d5d7fcaf81f88447a302ace5350`. Both reported semantic and static API/type PASS with no changes proposed. The exact existential-wrapper binding to the outer theorem was also checked. Actual elaboration and permitted axiom closure remain pending the hosted run.
