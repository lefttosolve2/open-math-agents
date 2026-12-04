import Mathlib

/-!
# F(m)F(n) divides F(mn) when gcd(m, n) = 1

The question asks: if `gcd(m, n) = 1`, prove that `u_n u_m` divides `u_{mn}` for all `m, n ≥ 1`, where `u_1 = u_2 = 1` and `u_n = u_{n-1} + u_{n-2}`.
Formalized here with `Nat.fib`, which has `fib 1 = fib 2 = 1` and the same recurrence.

Source: https://math.stackexchange.com/questions/592950
-/

namespace OMA.S_mse_592950

theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → Nat.fib n * Nat.fib m ∣ Nat.fib (m * n) := by
  sorry

end OMA.S_mse_592950
