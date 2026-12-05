import Mathlib

/-!
# Fibonacci(n) ≤ n! for n ≥ 0

The question: prove that `Fibonacci(n) ≤ n!` for `n ≥ 0`. The proof is induction on the pair of statements for `n` and `n + 1`.

Source: https://math.stackexchange.com/questions/154756
-/

namespace OMA.S_mse_154756

theorem main : ∀ n : ℕ, Nat.fib n ≤ Nat.factorial n := by
  sorry

end OMA.S_mse_154756
