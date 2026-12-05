import Mathlib

/-!
# The n-th Fibonacci number is less than 2^n

The question asks to prove that the `n`-th Fibonacci number is less than `2^n` for all `n > 0` (the body also says `n ≥ 0`; the statement here assumes `n > 0` as in the title). `F_0 = 0`, `F_1 = 1` (Mathlib `Nat.fib`).

Source: https://math.stackexchange.com/questions/1843128
-/

namespace OMA.S_mse_1843128

theorem main : ∀ n : ℕ, 0 < n → Nat.fib n < 2 ^ n := by
  sorry

end OMA.S_mse_1843128
