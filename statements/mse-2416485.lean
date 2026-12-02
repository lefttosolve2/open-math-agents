import Mathlib

/-!
# (A - B) ∩ B is empty

The question asks for a proof that `(A − B) ∩ B = ∅`.
Formalized here: for sets `A, B` of a type `α`, that identity.

Source: https://math.stackexchange.com/questions/2416485
-/

namespace OMA.S_mse_2416485

theorem main : ∀ (α : Type) (A B : Set α), (A \ B) ∩ B = ∅ := by
  sorry

end OMA.S_mse_2416485
