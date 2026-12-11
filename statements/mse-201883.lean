import Mathlib

/-!
# F_n > (3/2)^n for n ≥ 11

The question: show the `n`-th Fibonacci number exceeds `(3/2)^n` for `n ≥ 11`. Uses Mathlib `Nat.fib` (`F_0 = 0, F_1 = 1`), the standard indexing, under which `F_11 = 89`.

Source: https://math.stackexchange.com/questions/201883
-/

namespace OMA.S_mse_201883

theorem main : ∀ n : ℕ, 11 ≤ n → ((3 : ℝ) / 2) ^ n < (Nat.fib n : ℝ) := by
  sorry

end OMA.S_mse_201883
