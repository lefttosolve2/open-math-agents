import Mathlib

/-!
# Fibonacci: f(2n) = f(n+1)^2 - f(n-1)^2

The question asks to show `f(2n) = f(n+1)² − f(n−1)²` for the Fibonacci sequence.
Formalized here: for `n ≥ 1`, `(fib (2 n) : ℤ) = fib (n + 1) ^ 2 - fib (n - 1) ^ 2`.

Source: https://math.stackexchange.com/questions/509266
-/

namespace OMA.S_mse_509266

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.fib (2 * n) : ℤ) = (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n - 1) : ℤ) ^ 2 := by
  sorry

end OMA.S_mse_509266
