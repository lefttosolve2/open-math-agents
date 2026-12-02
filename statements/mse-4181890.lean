import Mathlib

/-!
# If 2^(2x-1) = (1/5)^x and log 2 = a then x = a/(a+1)

The question asks to prove that `x = a/(a+1)` where `a = log 10 2` and `2^(2x-1) = (1/5)^x`.
Formalized here with `a = Real.logb 10 2`.

Source: https://math.stackexchange.com/questions/4181890
-/

namespace OMA.S_mse_4181890

theorem main : ∀ x : ℝ, (2 : ℝ) ^ (2 * x - 1) = (1 / 5 : ℝ) ^ x → x = Real.logb 10 2 / (Real.logb 10 2 + 1) := by
  sorry

end OMA.S_mse_4181890
