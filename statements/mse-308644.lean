import Mathlib

/-!
# A ∪ (A ∩ B) = A

The question asks: to prove `A ∪ (A ∩ B) = A`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/308644
-/

namespace OMA.S_mse_308644

theorem main : ∀ (α : Type) (A B : Set α), A ∪ (A ∩ B) = A := by
  sorry

end OMA.S_mse_308644
