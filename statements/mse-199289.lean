import Mathlib

/-!
# The binomial sum with powers of 2 is 3^n

The question asks for a combinatorial proof that `∑_{i=0}^n C(n,i) 2^i = 3^n`.
Formalized here: that identity for every natural number `n`.

Source: https://math.stackexchange.com/questions/199289
-/

namespace OMA.S_mse_199289

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ i = 3 ^ n := by
  sorry

end OMA.S_mse_199289
