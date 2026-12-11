import Mathlib

/-!
# The sum of C(n, r) 2^r is 3^n

The question asks how to prove `∑_{r=0}^n C(n, r) 2^r = 3^n`.
Formalized here: that identity in the natural numbers.

Source: https://math.stackexchange.com/questions/258009
-/

namespace OMA.S_mse_258009

theorem main : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), n.choose r * 2 ^ r = 3 ^ n := by
  sorry

end OMA.S_mse_258009
