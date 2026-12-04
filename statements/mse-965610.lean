import Mathlib

/-!
# 2√n √(n+1) < 2n + 1

The question asks to prove that `2√n √(n+1) < 2n + 1` for all positive integers `n`.
Formalized here for natural `n > 0`, with the square roots taken in the reals.

Source: https://math.stackexchange.com/questions/965610
-/

namespace OMA.S_mse_965610

theorem main : ∀ n : ℕ, 0 < n → 2 * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) < 2 * (n : ℝ) + 1 := by
  sorry

end OMA.S_mse_965610
