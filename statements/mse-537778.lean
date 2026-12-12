import Mathlib

/-!
# If A(A(x)) = x for all x then A is one to one and onto

The question asks for a proof that `A(A(x)) = x` for all `x` implies `A` is one to one and onto.
Formalized here: that statement for a function `A : α → α`.

Source: https://math.stackexchange.com/questions/537778
-/

namespace OMA.S_mse_537778

theorem main : ∀ (α : Type) (A : α → α), (∀ x, A (A x) = x) → Function.Bijective A := by
  sorry

end OMA.S_mse_537778
