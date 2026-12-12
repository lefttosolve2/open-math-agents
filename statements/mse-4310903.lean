import Mathlib

/-!
# 2 + (a⁶ + b⁶ + c⁶)/3 ≥ ab + ac + bc for positive reals

The question asks: for positive real numbers `a, b, c`, prove that `2 + (a⁶ + b⁶ + c⁶)/3 ≥ ab + ac + bc`.

Source: https://math.stackexchange.com/questions/4310903
-/

namespace OMA.S_mse_4310903

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 + (a ^ 6 + b ^ 6 + c ^ 6) / 3 ≥ a * b + a * c + b * c := by
  sorry

end OMA.S_mse_4310903
