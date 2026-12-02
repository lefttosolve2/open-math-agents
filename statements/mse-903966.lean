import Mathlib

/-!
# If x^n = y^n and n is odd then x = y

The question asks for a proof that for real `x, y` and odd `n`, `x^n = y^n` implies `x = y`.
Formalized here: the statement for real `x, y` and odd natural `n`.

Source: https://math.stackexchange.com/questions/903966
-/

namespace OMA.S_mse_903966

theorem main : ∀ n : ℕ, Odd n → ∀ x y : ℝ, x ^ n = y ^ n → x = y := by
  sorry

end OMA.S_mse_903966
