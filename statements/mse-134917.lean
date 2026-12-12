import Mathlib

/-!
# The sum of r 3^r

The question asks for an induction proof of the formula for `∑_{r=1}^n r·3^r`.
Formalized here: `4 ∑_{r=0}^n r 3^r = (2n - 1) 3^(n+1) + 3` in the integers.

Source: https://math.stackexchange.com/questions/134917
-/

namespace OMA.S_mse_134917

theorem main : ∀ n : ℕ, 4 * ∑ r ∈ Finset.range (n + 1), (r : ℤ) * 3 ^ r = (2 * (n : ℤ) - 1) * 3 ^ (n + 1) + 3 := by
  sorry

end OMA.S_mse_134917
