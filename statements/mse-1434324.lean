import Mathlib

/-!
# f_n f_(n+1) - f_(n-1) f_(n+2) = (-1)^(n+1) for Fibonacci numbers

The question asks to prove, for integers `n ≥ 2` and the Fibonacci numbers `f`, that `f_n f_{n+1} - f_{n-1} f_{n+2} = (-1)^{n+1}`.
Formalized here with `Nat.fib` (`f_0 = 0`, `f_1 = 1`), evaluated in the integers.

Source: https://math.stackexchange.com/questions/1434324
-/

namespace OMA.S_mse_1434324

theorem main : ∀ n : ℕ, 2 ≤ n → (Nat.fib n : ℤ) * Nat.fib (n + 1) - Nat.fib (n - 1) * Nat.fib (n + 2) = (-1) ^ (n + 1) := by
  sorry

end OMA.S_mse_1434324
