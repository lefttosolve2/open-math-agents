import Mathlib

/-!
# The series Σ sin(1/n)/n converges

The question: prove that the series `∑_{n=1}^∞ sin(1/n)/n` converges. Stated as summability of `sin(1/n)/n` over `n ∈ ℕ` (the `n = 0` term is `0` in Lean). Since `|sin t| ≤ |t|`, `|sin(1/n)/n| ≤ 1/n²`, and `∑ 1/n²` converges.

Source: https://math.stackexchange.com/questions/699989
-/

namespace OMA.S_mse_699989

theorem main : Summable (fun n : ℕ => Real.sin (1 / (n : ℝ)) / (n : ℝ)) := by
  sorry

end OMA.S_mse_699989
