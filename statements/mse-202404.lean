import Mathlib

/-!
# |√(n² + 2)/(2n) − 1/2| < 1/(2n²) for n ≥ 1

The question: let `xₙ = √(n² + 2)/(2n)` for `n ∈ ℕ*`. Prove that `|xₙ − 1/2| < 1/(2n²)`. The proof uses `n √(n² + 2) < n² + 1`, which follows by squaring.

Source: https://math.stackexchange.com/questions/202404
-/

namespace OMA.S_mse_202404

theorem main : ∀ n : ℕ, 1 ≤ n → |Real.sqrt ((n : ℝ) ^ 2 + 2) / (2 * n) - 1 / 2| < 1 / (2 * (n : ℝ) ^ 2) := by
  sorry

end OMA.S_mse_202404
