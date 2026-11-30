# Five-cycle witness from minimum vertex count

Status: uncompiled candidate. No remote operation or Lean execution has
been performed for this append.

Independent semantic, static, and full-type review passed without a
requested edit for extension SHA256
`1c0dff2011121873e272c9913a3d19d4842628251938c32f943c1cea82f58fe8`
and guard SHA256
`b03628ce0b29d6cff836e2220007f86309d1f4b566840a64703d436b0bede1f4`.
The review checked all ten pairwise inequalities, the outer-theorem call,
the three closing-edge orientations, and the absence of an extra
positive-palette premise. Actual Lean elaboration remains pending.

The single new declaration is
`MathFleetColorCover.two_edge_path_five_cycle_of_order_minimality`.
It assumes a finite triangle-free graph that is not `k`-colorable, with
every strictly smaller finite triangle-free graph `k`-colorable. Given
edges `x-z` and `z-y` and the explicit inequality `x ≠ y`, it produces
vertices `a,b` satisfying

```lean
List.Pairwise (fun u v : V => u ≠ v) [x, z, y, b, a] ∧
  G.Adj y b ∧ G.Adj b a ∧ G.Adj a x
```

Together with the two hypothesis edges, this is exactly a simple cycle
`x-z-y-b-a-x` that contains the given two-edge path. The distinct-endpoint
premise excludes a backtracking walk.

## Proof

Triangle freeness first excludes the edge `x-y`. The independently
implemented `nonadjacent_three_edge_walk_of_order_minimality` gives
`x-a-b-y`. Looplessness excludes equality for each pair of adjacent
vertices. The nonedge `x-y` excludes `x=b` and `y=a`. Finally, `z=b`
would give the triangle `x-a-z-x`, and `z=a` would give the triangle
`z-b-y-z`. These facts give all ten inequalities for the five-element
list. The three closing edges follow by symmetry.

The named guard states the entire type independently, including all
minimality quantifiers, the distinct-endpoint premise, the ordered
five-vertex list, and every closing edge. No minimum-cover predicate
or positivity assumption on `k` is introduced.

## Assembly and limits

Append `Extension.lean` after the identification helpers and the outer
minimum-order theorem. Append `Guard.lean` after the resulting source.
`declaration_manifest.json` supplies the one source/guard name pair;
`manifest.json` records exact append/guard/dependency identities.

This append does not alter the pending nineteen-helper bundle. The
identified-graph helpers, outer walk theorem, and this corollary all
require a successful actual kernel run and acceptable transitive axiom
reports. No catalog target or parent conjecture is claimed.
