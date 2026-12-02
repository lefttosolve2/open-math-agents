import Mathlib

/-!
# A \ C = B \ C and A ∩ C = B ∩ C imply A = B

The question asks for a proof that if `A − C = B − C` and `A ∩ C = B ∩ C` then `A = B`.
Formalized here: that statement for sets of a type `α`.

Source: https://math.stackexchange.com/questions/2144738
-/

namespace OMA.S_mse_2144738

theorem main : ∀ (α : Type) (A B C : Set α), A \ C = B \ C → A ∩ C = B ∩ C → A = B := by
  sorry

end OMA.S_mse_2144738
