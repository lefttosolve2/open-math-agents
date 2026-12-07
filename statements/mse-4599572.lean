import Mathlib

/-!
# ∏_{i=2}^{n} (1 − 1/i²) = (n + 1)/(2n)

The question: prove `∏_{i=2}^{n} (1 − 1/i²) = (n + 1)/(2n)` for all `n ≥ 2`. Induction on `n`: `(n + 1)/(2n) · (1 − 1/(n + 1)²) = (n + 2)/(2(n + 1))`.

Source: https://math.stackexchange.com/questions/4599572
-/

namespace OMA.S_mse_4599572

theorem main : ∀ n : ℕ, 2 ≤ n → ∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ) ^ 2) = ((n : ℝ) + 1) / (2 * n) := by
  sorry

end OMA.S_mse_4599572
