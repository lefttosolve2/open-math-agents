import Mathlib

/-!
# (1+x)^n ≥ 1 + nx + n(n-1)x²/2

The question asks: for `x > 0` and integer `n ≥ 2`, prove `(1 + x)^n ≥ 1 + nx + n(n-1)x²/2`.
Formalized here for real `x > 0` and natural `n ≥ 2`.

Source: https://math.stackexchange.com/questions/370443
-/

namespace OMA.S_mse_370443

theorem main : ∀ (x : ℝ) (n : ℕ), 0 < x → 2 ≤ n → 1 + (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  sorry

end OMA.S_mse_370443
