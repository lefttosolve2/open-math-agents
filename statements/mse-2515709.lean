import Mathlib

/-!
# x_1 = sqrt 44, x_{n+1} = sqrt(3x_n + 1): every term is irrational

The question asks to prove that every term of `x_1 = √44`, `x_{n+1} = √(3x_n + 1)` (`n ≥ 1`) is irrational.
Formalized here for a real sequence with that recurrence: `x_n` is irrational for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2515709
-/

namespace OMA.S_mse_2515709

theorem main : ∀ x : ℕ → ℝ, x 1 = Real.sqrt 44 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = Real.sqrt (3 * x n + 1)) → ∀ n : ℕ, 1 ≤ n → Irrational (x n) := by
  sorry

end OMA.S_mse_2515709
