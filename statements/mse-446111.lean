import Mathlib

/-!
# If A is a subset of B then A intersect B = A

The question asks how to show that `A ⊆ B` implies `A ∩ B = A`.
Formalized here: that implication for sets.

Source: https://math.stackexchange.com/questions/446111
-/

namespace OMA.S_mse_446111

theorem main : ∀ (α : Type) (A B : Set α), A ⊆ B → A ∩ B = A := by
  sorry

end OMA.S_mse_446111
