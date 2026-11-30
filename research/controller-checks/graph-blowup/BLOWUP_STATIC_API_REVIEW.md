# Static API review of the blowup candidate

**No source changes proposed. This is not a Lean compilation result.** `Source.lean` remains byte-identical to `ColorCoverBlowup.lean`, SHA256 `0c84767f7bcbf9545ec89d5ff7f96fb7ccb1cc1ac167185104317946583ea2ba`.

The repository's pinned verifier records Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`. The following public dependency sources were retrieved at that exact commit by ordinary HTTP and inspected locally. No runtime was installed.

| Exact dependency source | SHA256 of retrieved bytes |
|---|---|
| [Coloring/Vertex.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean) | `356c9c97605ca43436c3092b69ba28176c4ebb3ee1f94aad767687808f1ebc6e` |
| [Maps.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Maps.lean) | `3532c4ca6e28b6f6d57b63aa7143b8509e3dcfd72e7d4fcabc2ecf5aedb44ee7` |
| [Clique.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Clique.lean) | `85240ba4c91c972d648f58a1dcbcc51ec105720ad791a94f179777685aa26e45` |

## Findings

- `SimpleGraph.comap` defines adjacency as adjacency of the images, with `comap_adj` proved by `Iff.rfl`. The candidate's direct `hxy` assignments and `change` steps therefore match the definition; no extra distinctness conjunct is missing.
- `Coloring.mk` takes a vertex-color function and a proof that adjacent vertices receive different colors. `Coloring.valid` returns that inequality. Both constructed colorings match this interface.
- `IsIndepSet` abbreviates set pairwise nonadjacency. The candidate supplies both membership proofs, the distinctness proof from adjacency, and the adjacency contradiction in the correct order. The unused incoming `hne` variables are harmless.
- In preimage transport, `Classical.choose (hf x)` supplies the required section, with equality oriented `f (s x) = x`. The two uses of `simpa only [hs]` rewrite exactly those composites. No nonempty type instance is required.
- In image transport, the two image witnesses substitute their target vertices. Adjacency between those targets is definitionally adjacency between the selected preimages in the comap graph.
- The final finite theorem is a direct specialization of the arbitrary-index theorem to `Fin r`.

The four named declarations in `Guard.lean` spell out the whole expected type. Their proof terms reference the four original declarations with explicit implicit arguments via `@_root_.MathFleetColorCover...`; they introduce no additional hypothesis and contain no command directives. `declaration_manifest.json` maps each source declaration to its named guard.

An independent semantic review by the complementary ordinary-proof task agreed with the same-index and boundary-case claims. Actual elaboration, guard acceptance, and allowed axiom closure remain the fixed hosted check's responsibility.
