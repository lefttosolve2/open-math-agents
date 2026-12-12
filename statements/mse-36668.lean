import Mathlib

/-!
# (A ∪ B) ∩ C ⊆ A ∪ (B ∩ C)

The question asks: to prove `(A ∪ B) ∩ C ⊆ A ∪ (B ∩ C)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/36668
-/

namespace OMA.S_mse_36668

theorem main : ∀ (α : Type) (A B C : Set α), (A ∪ B) ∩ C ⊆ A ∪ (B ∩ C) := by
  sorry

end OMA.S_mse_36668
