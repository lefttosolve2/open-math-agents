import Mathlib

/-!
# ∑_{k=1}^{n} k/(k + 1) ≤ n − 1/(n + 1)

The question: explain an induction proof of `∑_{k=1}^{n} k/(k + 1) ≤ n − 1/(n + 1)`. Stated for `n ≥ 1`. The step adds `(n + 1)/(n + 2) = 1 − 1/(n + 2)`, and `n − 1/(n + 1) + 1 − 1/(n + 2) ≤ (n + 1) − 1/(n + 2)`.

Source: https://math.stackexchange.com/questions/3133089
-/

namespace OMA.S_mse_3133089

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ((k : ℝ) + 1) ≤ n - 1 / ((n : ℝ) + 1) := by
  sorry

end OMA.S_mse_3133089
