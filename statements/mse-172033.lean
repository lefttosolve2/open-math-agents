import Mathlib

/-!
# A ∩ (B − C) = (A ∩ B) − (A ∩ C)

The question asks: to prove `A ∩ (B \ C) = (A ∩ B) \ (A ∩ C)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/172033
-/

namespace OMA.S_mse_172033

theorem main : ∀ (α : Type) (A B C : Set α), A ∩ (B \ C) = (A ∩ B) \ (A ∩ C) := by
  sorry

end OMA.S_mse_172033
