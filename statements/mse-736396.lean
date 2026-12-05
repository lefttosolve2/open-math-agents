import Mathlib

/-!
# 1/(2 sqrt(n+1)) <= sqrt(n+1) - sqrt(n) <= 1/(2 sqrt(n))

The question asks to show `1/(2√(n+1)) ≤ √(n+1) - √n ≤ 1/(2√n)`.
Formalized here for every natural `n ≥ 1` (the right-hand bound needs `n > 0`).

Source: https://math.stackexchange.com/questions/736396
-/

namespace OMA.S_mse_736396

theorem main : ∀ n : ℕ, 0 < n → 1 / (2 * Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) - Real.sqrt n ∧ Real.sqrt ((n : ℝ) + 1) - Real.sqrt n ≤ 1 / (2 * Real.sqrt n) := by
  sorry

end OMA.S_mse_736396
