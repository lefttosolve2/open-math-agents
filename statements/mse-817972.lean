import Mathlib

/-!
# Σ (1/2)ᵏ (1 − (−1)ᵏ/2) converges

The question: show that `∑_{k=1}^∞ (1/2)ᵏ (1 − (−1)ᵏ/2)` converges. Stated as summability over `k ∈ ℕ`. The terms are nonnegative and at most `(3/2)(1/2)ᵏ`, a convergent geometric series.

Source: https://math.stackexchange.com/questions/817972
-/

namespace OMA.S_mse_817972

theorem main : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 - (-1) ^ k / 2)) := by
  sorry

end OMA.S_mse_817972
