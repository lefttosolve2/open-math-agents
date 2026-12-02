import Mathlib

/-!
# Consecutive Fibonacci numbers are coprime

The question asks for a proof that `gcd(f_n, f_{n+1}) = 1` for the Fibonacci sequence.
Formalized here: for every natural number `n`, `Nat.gcd (Nat.fib n) (Nat.fib (n+1)) = 1`.

Source: https://math.stackexchange.com/questions/985769
-/

namespace OMA.S_mse_985769

theorem main : ∀ n : ℕ, Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) = 1 := by
  sorry

end OMA.S_mse_985769
