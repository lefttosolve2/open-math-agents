import Mathlib

/-!
# F(n) >= 2^(n/2) for Fibonacci numbers with n >= 6

The question asks to prove by induction that the Fibonacci numbers satisfy `F(n) ≥ 2^{n/2}` for `n ≥ 6`.
Formalized here with `Nat.fib` (`F(6) = 8`, matching the base case in the post) and the real power `2^{n/2}`.

Source: https://math.stackexchange.com/questions/1343337
-/

namespace OMA.S_mse_1343337

theorem main : ∀ n : ℕ, 6 ≤ n → (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Nat.fib n := by
  sorry

end OMA.S_mse_1343337
