import Mathlib

/-!
# sqrt((2x^2 - 2x + 1)/2) >= 1/(x + 1/x) for 0 < x < 1

The question asks to prove `√((2x² - 2x + 1)/2) ≥ 1/(x + 1/x)` for `0 < x < 1`.
Formalized here over `ℝ` exactly so.

Source: https://math.stackexchange.com/questions/988546
-/

namespace OMA.S_mse_988546

theorem main : ∀ x : ℝ, 0 < x → x < 1 → 1 / (x + 1 / x) ≤ Real.sqrt ((2 * x ^ 2 - 2 * x + 1) / 2) := by
  sorry

end OMA.S_mse_988546
