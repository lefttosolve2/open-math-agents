import Mathlib

/-!
# F(n-m-1)F(n) + F(n-m)F(n+1) is even when 3 | n+m

The question asks: if `3` divides `n + m`, show that `F_{n-m-1} F_n + F_{n-m} F_{n+1}` is an even integer, where `F` is the Fibonacci sequence.
Formalized here with `Nat.fib` and natural `m < n`, so that every index is a natural number.

Source: https://math.stackexchange.com/questions/2775656
-/

namespace OMA.S_mse_2775656

theorem main : ∀ m n : ℕ, m < n → 3 ∣ n + m → Even (Nat.fib (n - m - 1) * Nat.fib n + Nat.fib (n - m) * Nat.fib (n + 1)) := by
  sorry

end OMA.S_mse_2775656
