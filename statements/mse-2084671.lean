import Mathlib

/-!
# r = √q + √(2q) is a root of x⁴ − 6qx² + q²

The question: show that `r = √q + √(2q)` is a zero of `f(x) = x⁴ − 6qx² + q²`. Stated for real `q ≥ 0`. Writing `q = s²` with `s ≥ 0` gives `r = s(1 + √2)`, and `(1 + t)⁴ − 6(1 + t)² + 1 = (t² − 2)(t² + 4t + 2)` vanishes at `t = √2`.

Source: https://math.stackexchange.com/questions/2084671
-/

namespace OMA.S_mse_2084671

theorem main : ∀ q : ℝ, 0 ≤ q → (Real.sqrt q + Real.sqrt (2 * q)) ^ 4 - 6 * q * (Real.sqrt q + Real.sqrt (2 * q)) ^ 2 + q ^ 2 = 0 := by
  sorry

end OMA.S_mse_2084671
