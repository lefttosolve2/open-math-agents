import Mathlib

/-!
# F_{2n} = F_n (F_{n+1} + F_{n-1})

The question asks for a proof of the Fibonacci identity `F_{2n} = F_n (F_{n+1} + F_{n-1})`.
Formalized here: for every natural number `n`, `Nat.fib (2 * n) = Nat.fib n * (Nat.fib (n + 1) + Nat.fib (n - 1))` (for `n = 0` both sides are `0`).

Source: https://math.stackexchange.com/questions/1505233
-/

namespace OMA.S_mse_1505233

theorem main : ∀ n : ℕ, Nat.fib (2 * n) = Nat.fib n * (Nat.fib (n + 1) + Nat.fib (n - 1)) := by
  sorry

end OMA.S_mse_1505233
