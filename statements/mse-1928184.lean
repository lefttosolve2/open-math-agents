import Mathlib

/-!
# n! > n · F_n for n > 3

The question asks to show by induction that `n! > n · F_n` for all `n > 3`, where `F_n` is the `n`-th Fibonacci number (Mathlib `Nat.fib`).

Source: https://math.stackexchange.com/questions/1928184
-/

namespace OMA.S_mse_1928184

theorem main : ∀ n : ℕ, 3 < n → n * Nat.fib n < Nat.factorial n := by
  sorry

end OMA.S_mse_1928184
