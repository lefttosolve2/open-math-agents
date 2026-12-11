import Mathlib

/-!
# A subset of B with A infinite makes B infinite

The question asks whether a proof is correct that `A` infinite and `A ⊆ B` imply `B` infinite.
Formalized here: for sets `A B` with `A` infinite and `A ⊆ B`, `B` is infinite.

Source: https://math.stackexchange.com/questions/694249
-/

namespace OMA.S_mse_694249

theorem main : ∀ (α : Type) (A B : Set α), A.Infinite → A ⊆ B → B.Infinite := by
  sorry

end OMA.S_mse_694249
