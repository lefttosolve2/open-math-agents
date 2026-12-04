import Mathlib

/-!
# x_(n+1) = x_n^2/2 - 1 with x_1 = 3 is increasing, bounded below, unbounded above

The question asks to show that the sequence with `x_1 = 3` and `x_{n+1} = (1/2) x_n^2 - 1` is increasing, bounded below, and unbounded above.
Formalized here for any real sequence `x` with those two properties, indexed from `n = 1`.

Source: https://math.stackexchange.com/questions/2997083
-/

namespace OMA.S_mse_2997083

theorem main : ∀ x : ℕ → ℝ, x 1 = 3 → (∀ n, 1 ≤ n → x (n + 1) = 1 / 2 * x n ^ 2 - 1) → (∀ n, 1 ≤ n → x n < x (n + 1)) ∧ (∃ L : ℝ, ∀ n, 1 ≤ n → L ≤ x n) ∧ (∀ M : ℝ, ∃ n, 1 ≤ n ∧ M < x n) := by
  sorry

end OMA.S_mse_2997083
