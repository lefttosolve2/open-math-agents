import Mathlib

/-!
# ∑ sin(1/n²) converges

The question: show that `∑_{n=1}^∞ sin(1/n²)` converges. Stated with the index shifted to start at `0`: `∑ sin(1/(n+1)²)`, as `Summable`. `|sin t| ≤ |t|`, so the terms are bounded by `1/(n+1)²`, a convergent `p`-series.

Source: https://math.stackexchange.com/questions/1671033
-/

namespace OMA.S_mse_1671033

theorem main : Summable (fun n : ℕ => Real.sin (1 / ((n : ℝ) + 1) ^ 2)) := by
  sorry

end OMA.S_mse_1671033
