import Mathlib

/-!
# A - B = A iff B - A = B

The question asks for a proof that `A - B = A ⇔ B - A = B` for sets.
Formalized here: for sets `A B` in any type, `A \ B = A ↔ B \ A = B`.

Source: https://math.stackexchange.com/questions/4227751
-/

namespace OMA.S_mse_4227751

theorem main : ∀ (α : Type) (A B : Set α), A \ B = A ↔ B \ A = B := by
  sorry

end OMA.S_mse_4227751
