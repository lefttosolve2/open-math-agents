import Mathlib

/-!
# √(n+1)/((n+1)²+1) < √n/(n²+1) for n ≥ 1

The question: show `√(n+1)/((n+1)²+1) < √n/(n²+1)` for all `n ≥ 1`, so the sequence `√n/(n²+1)` is decreasing. Stated for natural `n` cast to the reals.

Source: https://math.stackexchange.com/questions/236987
-/

namespace OMA.S_mse_236987

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + 1) < Real.sqrt (n : ℝ) / ((n : ℝ) ^ 2 + 1) := by
  sorry

end OMA.S_mse_236987
