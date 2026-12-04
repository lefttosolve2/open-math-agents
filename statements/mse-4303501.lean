import Mathlib

/-!
# 2^x > x for every real x

The question asks to prove `2^x > x` for every real number `x`.
Formalized here with the real power `(2 : ℝ) ^ x`.

Source: https://math.stackexchange.com/questions/4303501
-/

namespace OMA.S_mse_4303501

theorem main : ∀ x : ℝ, x < (2 : ℝ) ^ x := by
  sorry

end OMA.S_mse_4303501
