import Mathlib

/-!
# A surjective function has a right inverse

The question asks for a proof that a surjective function has a right inverse.
Formalized here: for a surjective `f : α → β` there is `g : β → α` with `f (g b) = b` for all `b`.

Source: https://math.stackexchange.com/questions/440832
-/

namespace OMA.S_mse_440832

theorem main : ∀ (α β : Type) (f : α → β), Function.Surjective f → ∃ g : β → α, ∀ b, f (g b) = b := by
  sorry

end OMA.S_mse_440832
