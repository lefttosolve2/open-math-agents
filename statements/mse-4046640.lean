import Mathlib

/-!
# x_{n+1} = √(2 + x_n) with x_1 = 1 is increasing

The question asks to prove that the sequence with `x_1 = 1` and `x_{n+1} = (2 + x_n)^{1/2}` is monotone increasing.
Formalized here for any real sequence satisfying those conditions: `x_n < x_{n+1}` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/4046640
-/

namespace OMA.S_mse_4046640

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 → (∀ n, 1 ≤ n → x (n + 1) = Real.sqrt (2 + x n)) → ∀ n, 1 ≤ n → x n < x (n + 1) := by
  sorry

end OMA.S_mse_4046640
