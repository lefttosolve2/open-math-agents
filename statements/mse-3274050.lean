import Mathlib

/-!
# x⁵ − 3x = 1 has a root in (1, 2) and at least three real roots

The question: show that `x⁵ − 3x = 1` has at least one root in `(1, 2)` and at least three roots in `ℝ`. With `f(x) = x⁵ − 3x`: `f(−2) = −26`, `f(−1) = 2`, `f(0) = 0`, `f(1) = −2`, `f(2) = 26`, so by the intermediate value theorem `f = 1` somewhere in each of `(−2, −1)`, `(−1, 0)` and `(1, 2)`.

Source: https://math.stackexchange.com/questions/3274050
-/

namespace OMA.S_mse_3274050

theorem main : (∃ x ∈ Set.Ioo (1 : ℝ) 2, x ^ 5 - 3 * x = 1) ∧ ∃ x y z : ℝ, x < y ∧ y < z ∧ x ^ 5 - 3 * x = 1 ∧ y ^ 5 - 3 * y = 1 ∧ z ^ 5 - 3 * z = 1 := by
  sorry

end OMA.S_mse_3274050
