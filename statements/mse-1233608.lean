import Mathlib

/-!
# Primes of the form n^2 + 4n

The question asks for all prime numbers of the form `n² + 4n`.
Formalized here: for a natural number `n`, `n ^ 2 + 4 * n` is prime exactly when `n = 1`.

Source: https://math.stackexchange.com/questions/1233608
-/

namespace OMA.S_mse_1233608

theorem main : ∀ n : ℕ, (n ^ 2 + 4 * n).Prime ↔ n = 1 := by
  sorry

end OMA.S_mse_1233608
