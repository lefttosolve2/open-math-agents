import Mathlib

/-!
# Σ (2n + 1)/(n²(n + 1)²) converges

The question: does `Σ_{n≥1} (2n + 1)/(n²(n + 1)²)` converge? It does: the terms are at most `3/n²`. The sum is indexed from `n = 0`; that term is `0`, since division by zero is `0` in Lean.

Source: https://math.stackexchange.com/questions/1331461
-/

namespace OMA.S_mse_1331461

theorem main : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
  sorry

end OMA.S_mse_1331461
