import Mathlib

/-!
# cos(π/10) cos(3π/10) = √5/4

The question: prove that `cos(π/10) cos(3π/10) = √5/4`. By product-to-sum this is `½(cos(π/5) + cos(2π/5))`, with `cos(π/5) = (1 + √5)/4` and `cos(2π/5) = 2cos²(π/5) − 1 = (√5 − 1)/4`.

Source: https://math.stackexchange.com/questions/4299942
-/

namespace OMA.S_mse_4299942

theorem main : Real.cos (Real.pi / 10) * Real.cos (3 * Real.pi / 10) = Real.sqrt 5 / 4 := by
  sorry

end OMA.S_mse_4299942
