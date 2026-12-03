import Mathlib

/-!
# Prime factors of 3^32 - 2^32 below 100

The question asks for the prime factors of `3^32 - 2^32` that are below `100`.
Formalized here: the primes below `100` dividing `3^32 - 2^32` are exactly `5, 13, 17, 97`.

Source: https://math.stackexchange.com/questions/413967
-/

namespace OMA.S_mse_413967

theorem main : (Finset.range 100).filter (fun p : ℕ => p.Prime ∧ p ∣ 3 ^ 32 - 2 ^ 32) = {5, 13, 17, 97} := by
  sorry

end OMA.S_mse_413967
