import Mathlib

/-!
# A ⊆ B, B ⊆ C, C ⊆ A imply B = C

The question asks for a proof that `A ⊆ B`, `B ⊆ C`, `C ⊆ A` imply `B = C`.
Formalized here: that statement for sets in any type.

Source: https://math.stackexchange.com/questions/15188
-/

namespace OMA.S_mse_15188

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ B → B ⊆ C → C ⊆ A → B = C := by
  sorry

end OMA.S_mse_15188
