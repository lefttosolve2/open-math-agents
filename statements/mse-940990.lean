import Mathlib

/-!
# The binomial coefficients of order n sum to 2^n

The question asks for a combinatorial proof of `∑_{k=0}^n C(n,k) = 2^n`.
Formalized here: that identity.

Source: https://math.stackexchange.com/questions/940990
-/

namespace OMA.S_mse_940990

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := by
  sorry

end OMA.S_mse_940990
