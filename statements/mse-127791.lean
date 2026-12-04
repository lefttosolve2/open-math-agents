import Mathlib

/-!
# A sequence with telescoping reciprocal sums is arithmetic

The question takes a sequence with `u_i ≠ 0` and `1/(u_1 u_2) + ... + 1/(u_{n-1} u_n) = (n - 1)/(u_1 u_n)` for all `n ≥ 3`, and asks to show that `(u_n)` is an arithmetic sequence.
Formalized here with the sum over `i ∈ [1, n)`; the conclusion is that `u (n + 1) - u n` is the same constant for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/127791
-/

namespace OMA.S_mse_127791

theorem main : ∀ u : ℕ → ℝ, (∀ i, u i ≠ 0) → (∀ n : ℕ, 3 ≤ n → ∑ i ∈ Finset.Ico 1 n, 1 / (u i * u (i + 1)) = ((n : ℝ) - 1) / (u 1 * u n)) → ∃ d : ℝ, ∀ n : ℕ, 1 ≤ n → u (n + 1) = u n + d := by
  sorry

end OMA.S_mse_127791
