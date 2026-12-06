import Mathlib

/-!
# ∑_{k=1}^n 1/k > ln(n+1) for n ≥ 1

The question: prove `∑_{k=1}^{n} 1/k > ln(n + 1)` for all `n ≥ 1`. Induction: `ln 2 < 1`, and `ln(n + 2) = ln(n + 1) + ln((n + 2)/(n + 1)) < ln(n + 1) + 1/(n + 1)` since `ln x < x − 1` for `x ≠ 1`.

Source: https://math.stackexchange.com/questions/1449561
-/

namespace OMA.S_mse_1449561

theorem main : ∀ n : ℕ, 1 ≤ n → Real.log ((n : ℝ) + 1) < ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  sorry

end OMA.S_mse_1449561
