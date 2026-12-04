import Mathlib

/-!
# The only prime p with 2^p + p^2 prime is p = 3

The question asks for all primes `p` such that `2^p + p^2` is also prime. The answer is `p = 3` (giving `17`).

Source: https://math.stackexchange.com/questions/3010283
-/

namespace OMA.S_mse_3010283

theorem main : {p : ℕ | p.Prime ∧ (2 ^ p + p ^ 2).Prime} = {3} := by
  sorry

end OMA.S_mse_3010283
