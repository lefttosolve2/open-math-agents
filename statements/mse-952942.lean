import Mathlib

/-!
# The only prime of the form 2^(2^n) + 5 is 7

The question asks for all primes of the form `2^(2ⁿ) + 5` with `n` a nonnegative integer.
Formalized here as: `2^(2ⁿ) + 5` is prime if and only if `n = 0` (giving `7`).

Source: https://math.stackexchange.com/questions/952942
-/

namespace OMA.S_mse_952942

theorem main : ∀ n : ℕ, (2 ^ (2 ^ n) + 5).Prime ↔ n = 0 := by
  sorry

end OMA.S_mse_952942
