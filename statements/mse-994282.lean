import Mathlib

/-!
# A function has an inverse iff it is bijective

The question asks to prove that a function has a two-sided inverse exactly when it is bijective.
Formalized here: bijective iff some `g` is both a left and a right inverse.

Source: https://math.stackexchange.com/questions/994282
-/

namespace OMA.S_mse_994282

theorem main : ∀ (α β : Type) (f : α → β), Function.Bijective f ↔ ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  sorry

end OMA.S_mse_994282
