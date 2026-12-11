import Mathlib

/-!
# If A union B = B then A is a subset of B

The question asks how to show that `A ∪ B = B` implies `A ⊂ B`.
Formalized here: that implication for sets.

Source: https://math.stackexchange.com/questions/1630521
-/

namespace OMA.S_mse_1630521

theorem main : ∀ (α : Type) (A B : Set α), A ∪ B = B → A ⊆ B := by
  sorry

end OMA.S_mse_1630521
