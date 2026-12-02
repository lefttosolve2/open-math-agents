import Mathlib

/-!
# The set of prime numbers is countable

The question asks whether the set of all primes is countable.
Formalized here: `{p : ℕ | p.Prime}` is countable.

Source: https://math.stackexchange.com/questions/2000900
-/

namespace OMA.S_mse_2000900

theorem main : {p : ℕ | Nat.Prime p}.Countable := by
  sorry

end OMA.S_mse_2000900
