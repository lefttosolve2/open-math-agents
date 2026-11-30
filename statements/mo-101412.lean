import Mathlib

/-!
# Uniform Embedding into Euclidean Space

Source: https://mathoverflow.net/questions/101412
Credit: @yhay81

The question asks when a locally compact, separable metric space `X` is uniformly
equivalent to a closed subset `Y` of some Euclidean space `ℝⁿ`, that is, when there is a
bijection `f : X → Y` such that `f` and `f⁻¹` are uniformly continuous. A comment on the
question points out that the closedness requirement already fails for the open interval
`X = (0,1) ⊆ ℝ`: it is locally compact and separable (and embeds topologically into `ℝ`),
but it is not uniformly equivalent to any closed subset of any `ℝⁿ`.

That claim is stated here: the open interval `(0,1)` is locally compact and separable, and
for no `n` is there a closed set `Y ⊆ ℝⁿ` with a uniform equivalence (`≃ᵤ`, a bijection
that is uniformly continuous with uniformly continuous inverse) between `(0,1)` and `Y`.

Not stated here: the general question of which spaces admit such an embedding, which the
source leaves open.
-/

namespace OMA.S_mo_101412

theorem main :
    LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) ∧ TopologicalSpace.SeparableSpace (Set.Ioo (0 : ℝ) 1) ∧
      ¬ ∃ (n : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n))),
          IsClosed Y ∧ Nonempty (Set.Ioo (0 : ℝ) 1 ≃ᵤ Y) := by
  sorry

end OMA.S_mo_101412
