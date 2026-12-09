import Mathlib

/-!
# If n! + n^2 + 1 is prime then n^2 + 1 is prime

The question asks to prove that if `n! + n^2 + 1` is prime then `n^2 + 1` is also prime. The statement assumes `n ≥ 1` (for `n = 0`, `0! + 0 + 1 = 2` is prime but `0^2 + 1 = 1` is not).

Source: https://math.stackexchange.com/questions/2616563
-/

namespace OMA.S_mse_2616563

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.factorial n + (n ^ 2 + 1)).Prime → (n ^ 2 + 1).Prime := by
  sorry

end OMA.S_mse_2616563
