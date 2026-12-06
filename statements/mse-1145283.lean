import Mathlib

/-!
# The cube root of 2 is irrational

The question: prove that the cube root of `2` is irrational. Stated for any real `x` with `x³ = 2`. Such `x` is not an integer (an integer `y` with `y³ = 2` would be even, `y = 2k`, giving `8k³ = 2`), so it is irrational, being a root of `X³ − 2`.

Source: https://math.stackexchange.com/questions/1145283
-/

namespace OMA.S_mse_1145283

theorem main : ∀ x : ℝ, x ^ 3 = 2 → Irrational x := by
  sorry

end OMA.S_mse_1145283
