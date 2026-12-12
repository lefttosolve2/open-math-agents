import Mathlib

/-!
# The only prime p with p + 10 and p + 14 prime is p = 3

The question asks for which primes `p` the numbers `p + 10` and `p + 14` are also prime. The answer is `p = 3` only.

Source: https://math.stackexchange.com/questions/942094
-/

namespace OMA.S_mse_942094

theorem main : {p : ℕ | p.Prime ∧ (p + 10).Prime ∧ (p + 14).Prime} = {3} := by
  sorry

end OMA.S_mse_942094
