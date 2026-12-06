import Mathlib

/-!
# P(A) ∪ P(B) ⊆ P(A ∪ B)

The question: prove `𝒫(A) ∪ 𝒫(B) ⊆ 𝒫(A ∪ B)`. Stated for sets in any type. If `X ⊆ A` then `X ⊆ A ∪ B`, and likewise for `B`.

Source: https://math.stackexchange.com/questions/1482120
-/

namespace OMA.S_mse_1482120

theorem main : ∀ (α : Type) (A B : Set α), 𝒫 A ∪ 𝒫 B ⊆ 𝒫 (A ∪ B) := by
  sorry

end OMA.S_mse_1482120
