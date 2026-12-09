import Mathlib

/-!
# No strictly increasing arithmetic progression consists only of primes

The question: prove that there is no strictly increasing (infinite) arithmetic sequence in which all elements are primes. If `a + kd` is prime for every `k` with `d > 0`, then `a` is prime, but the term with `k = a` is `a(1 + d)`, a product of two factors greater than `1`.

Source: https://math.stackexchange.com/questions/496568
-/

namespace OMA.S_mse_496568

theorem main : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, (a + k * d).Prime := by
  sorry

end OMA.S_mse_496568
