import Mathlib

/-!
# F_{n+1}² − F_{n−1}² = F_{2n}

The question: prove `F²_{n+1} − F²_{n−1} = F_{2n}` for the Fibonacci numbers, for `n ≥ 1`. With `n = m + 1`, `F_{2m+2} = F_m F_{m+1} + F_{m+1} F_{m+2}` by the addition formula, and `F_{m+2} = F_m + F_{m+1}`; both sides equal `2 F_m F_{m+1} + F²_{m+1}`. The difference is taken in `ℤ`.

Source: https://math.stackexchange.com/questions/2690096
-/

namespace OMA.S_mse_2690096

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n - 1) : ℤ) ^ 2 = Nat.fib (2 * n) := by
  sorry

end OMA.S_mse_2690096
