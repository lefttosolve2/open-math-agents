# Independent review: four normalization prerequisites

**Verdict: semantic and static API review passed. No change proposed; author files were not edited. No Lean compilation or kernel-verification claim is made.**

| Reviewed file | Bytes | SHA256 |
|---|---:|---|
| `Source.lean` | 23,998 | `e3e5a4c2569820f8e5064a1c5f5eb665ebbce26a3903ccd894e3a95efba9f7ec` |
| `Guard.lean` | 1,492 | `a3c646e6109d3203fd45b81c67e6b657b4511541c2f8da3137eb589c1ca6b1c2` |

The source preserves the entire 19,959-byte isolated-extension bundle as its prefix, SHA256 `1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99`.

## Reviewed declarations

- `surjective_comap_coloring_exists_iff`: a chosen section restricts a blowup coloring to its base; composition with the surjection transports a base coloring back. The proof works for arbitrary palettes, including empty ones, and arbitrary vertex types.
- `surjective_comap_cliqueFree_three_iff`: surjectivity supplies three representatives of a base triangle. Conversely, the images of a blowup triangle are pairwise adjacent; looplessness ensures the required distinctness through the standard triple-clique lemma. No finite-vertex assumption is needed.
- `isolatedExtension_colorable_iff`: restriction is immediate; extension uses the explicitly supplied `hk : 0 < k` to color every isolate. This premise is necessary: an empty base with nonempty isolates fails the equivalence at `k = 0`.
- `isolatedExtension_cliqueFree_three_iff`: original triangles embed, and every triangle in the extension must consist entirely of original vertices. The constructor split and simplification of false adjacency cases follow the already inspected source pattern.

All four named guards match the complete declaration types, including implicit type parameters, explicit palette universes, surjectivity, and the positive-palette premise. The explicit type parameter `W` in the isolated-extension theorems correctly replaces the unused section variable; the corresponding guards contain no extra implicit `W`.

The proof uses the exact Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. The previously retrieved `Maps.lean`, `Coloring/Vertex.lean`, and `Clique.lean` establish the comap adjacency, coloring-constructor/validity, and clique interfaces used here. The chosen-section rewrites, adjacency conversions, and triple-clique argument shapes match those definitions. Actual elaboration, named-guard acceptance, and permitted axiom closure remain the hosted runner's checks.
