import Mathlib

/-!
# x_0 = 0, n x_n = (n+2) x_{n-1} + 1: closed form

The question asks to solve the recurrence `x_0 = 0`, `n x_n = (n + 2) x_{n-1} + 1` for `n > 0`.
Formalized here over `ℝ`: the solution is `x_n = (n + 1)(n + 2)/4 - 1/2` for every `n`.

Source: https://math.stackexchange.com/questions/1801797
-/

namespace OMA.S_mse_1801797

theorem main : ∀ x : ℕ → ℝ, x 0 = 0 → (∀ n : ℕ, 0 < n → (n : ℝ) * x n = ((n : ℝ) + 2) * x (n - 1) + 1) → ∀ n : ℕ, x n = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 4 - 1 / 2 := by
  sorry

end OMA.S_mse_1801797
