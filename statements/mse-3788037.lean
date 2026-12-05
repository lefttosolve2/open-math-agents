import Mathlib

/-!
# There is no rational r with 2ʳ = 3

The question asks to prove that there is no rational number `r` such that `2ʳ = 3`.
Formalized here with the real power `(2 : ℝ) ^ (r : ℝ)`.

Source: https://math.stackexchange.com/questions/3788037
-/

namespace OMA.S_mse_3788037

theorem main : ¬ ∃ r : ℚ, (2 : ℝ) ^ (r : ℝ) = 3 := by
  sorry

end OMA.S_mse_3788037
