import Mathlib

/-!
# ln(1+n) ≤ Σ_{i=1}^n 1/i ≤ 1 + ln n

The question: demonstrate by induction the inequality `ln(1 + n) ≤ Σ_{i=1}^n 1/i ≤ 1 + ln(n)`. Stated for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/314137
-/

namespace OMA.S_mse_314137

theorem main : ∀ n : ℕ, 1 ≤ n → Real.log (1 + n) ≤ ∑ i ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / i ∧ ∑ i ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / i ≤ 1 + Real.log n := by
  sorry

end OMA.S_mse_314137
