# Independent review: isolated-vertex color-cover invariance

**Verdict: semantic and static API review passed. No source change proposed. This is not a Lean compilation or kernel-verification verdict.** The reviewer left the author's files unchanged.

| Reviewed file | Bytes | SHA256 |
|---|---:|---|
| `isolated_vertex_formal/Source.lean` | 19,959 | `1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99` |
| `isolated_vertex_formal/Guard.lean` | 3,343 | `e330d171526fa50c94f6a60a95bf744ad72d085eb53148b49c572019834a358d` |
| `isolated_vertex_formal/declaration_manifest.json` | 695 | `b0d229b4ee59a2c8965e03478deed8df13c3b7966c98a50f9f83979eafc01b9b` |

The complete 13,807-byte blowup candidate is an unchanged prefix of the reviewed source, with SHA256 `0c84767f7bcbf9545ec89d5ff7f96fb7ccb1cc1ac167185104317946583ea2ba`.

## Findings

- **Adjacency:** `isolatedExtension` inherits precisely the edges of `G` between two `Sum.inl` vertices. Every edge involving `Sum.inr` is false. Symmetry and looplessness follow by the displayed constructor cases.
- **Independence:** the image/preimage proofs supply both membership proofs, distinctness derived from adjacency, and the adjacency contradiction in the order required by `IsIndepSet`.
- **Coloring:** the constructed coloring restricts to `c x` on original vertices and gives every isolated vertex the selected apex color `a`. The local `Coloring.mk` function reduces definitionally after the sum-constructor split. Thus `have hab : a = b := hCx` is valid in the isolated branch, and `hba hab.symm` supplies the contradiction.
- **Boundary cases:** the reverse argument receives `a : Fin k` as a quantified input, so it chooses no color without a witness. The statements need no extra `k > 0`, `Nonempty J`, or finite-vertex hypothesis. Empty palettes and empty index types retain the literal quantified semantics.
- **Named guards:** all four isolated-vertex guards match the complete source types, including the implicit type parameters and every independence and covering condition. The guard file contains no `#` commands.

The API review uses the exact Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`: the inspected `Coloring/Vertex.lean` defines `Coloring.mk` and `Coloring.valid` with the interfaces used here, and `Clique.lean` defines `IsIndepSet` as set pairwise nonadjacency. Their public source URLs and response hashes are recorded in the companion `STATIC_API_REVIEW.md`.

For the combined eight-helper check, the reviewed isolated source already includes the four blowup helpers. Both the blowup and isolated guard files and declaration manifests must be combined; the isolated guard/manifest above intentionally cover only its four new declarations. Hosted elaboration, full-guard acceptance, and permitted axiom closure remain required.
