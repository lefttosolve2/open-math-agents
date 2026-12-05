import Mathlib

/-!
# If x * x = x for an integer x then x = 0 or x = 1

The question asks to prove from the integer axioms that `x * x = x` implies `x = 0` or `x = 1`.
Formalized here: `∀ x : ℤ, x * x = x → x = 0 ∨ x = 1`.

Source: https://math.stackexchange.com/questions/3097988
-/

namespace OMA.S_mse_3097988

theorem main : ∀ x : ℤ, x * x = x → x = 0 ∨ x = 1 := by
  sorry

end OMA.S_mse_3097988
