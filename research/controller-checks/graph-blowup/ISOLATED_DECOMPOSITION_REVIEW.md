# Isolated-vertex decomposition

Status: ordinary mathematical and API review complete; Lean compilation pending.

An independent peer review also passed without requesting a source change.
It reviewed the final 1,714-byte extension at SHA256
`fdaeeb626e2f87105442b24936b4df8e86e9d4c111a776637f23074a89b8e42f`,
the full source at SHA256
`4a1eeeffc2092b8a8251171bb04324cd0c4bd372fd8646f42aeb85bbf8c146d1`,
and the named guard at SHA256
`6ebc6fa14b93eb520aeff82def7854919f3f8a4b8ac4fe65223b482c29c9a2b4`.

The new declaration is
`MathFleetColorCover.isolated_vertex_induced_decomposition`:

```lean
∀ {V : Type u} (G : SimpleGraph V) (a : V),
  (∀ x : V, ¬ G.Adj a x) →
    Nonempty
      (MathFleetColorCover.isolatedExtension
        (G.induce {x : V | x ≠ a}) Unit ≃g G)
```

It applies to arbitrary vertex types. It requires only that the displayed
vertex is isolated. It has no finiteness, colorability, chromatic-number,
minimality, or color-cover hypotheses.

## Construction and proof

The underlying equivalence sends a left-summand subtype vertex to its value
and the single right-summand vertex to `a`. Its inverse sends `a` to the right
summand and every other vertex to the left summand. The proof uses classical
decidability of equality, and proves both inverse identities explicitly.

There are four adjacency cases. With both vertices in the left summand,
adjacency is definitionally the adjacency of the induced graph, hence of
`G`. In each of the other three cases the extension has no edge. In `G`,
the same absence follows from the isolation hypothesis, using graph
symmetry when `a` is the second endpoint.

The graph-isomorphism construction uses `toEquiv` and `map_rel_iff'`, as in
the pinned Mathlib graph API. The latter field has the orientation
`G.Adj (e x) (e y) ↔ source.Adj x y`.

## Files and provenance

`Extension.lean` contains only this new theorem and its namespace.
`Source.lean` consists of the exact 19,959-byte prefix from the existing
combined blowup and isolates source followed by the extension. The prefix
SHA256 is
`1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99`.
`Guard.lean` states the complete theorem type and references the exact
root-qualified source declaration. `manifest.json` binds all three proof
files and the guard/source declaration pair through exact hashes.

The only API source consulted for the isomorphism and induced adjacency
was the locally materialized `Mathlib/Combinatorics/SimpleGraph/Maps.lean`
at the controller bundle pin
`0df444a360eaa60ab8c11dca51a86af692955474`.

No runtime was launched, no remote was changed, and no catalog target was
claimed. This is a generic structural bridge. The pending hosted check
must establish elaboration, full-type guard agreement, and acceptable
transitive axioms before the theorem is described as kernel checked.
