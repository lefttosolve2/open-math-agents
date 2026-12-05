import Mathlib

/-!
# Sum of 1/k^2 is at most 2 - 1/n

The question asks for an induction proof that `1/1² + ⋯ + 1/n² ≤ 2 − 1/n` for `n ≥ 1`.
Formalized here: for every `n ≥ 1`, `∑_{k=1}^n 1/k² ≤ 2 − 1/n` in `ℝ`.

Source: https://math.stackexchange.com/questions/656791
-/

namespace OMA.S_mse_656791

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  sorry

end OMA.S_mse_656791
