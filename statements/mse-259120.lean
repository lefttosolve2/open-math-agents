import Mathlib

/-!
# Adding the same element to both sides of an equation

The question asks why `a = b` implies `a + c = b + c` for an operation `+`.
Formalized here: that implication for any type with an addition.

Source: https://math.stackexchange.com/questions/259120
-/

namespace OMA.S_mse_259120

theorem main : ∀ (α : Type) [Add α] (a b c : α), a = b → a + c = b + c := by
  sorry

end OMA.S_mse_259120
