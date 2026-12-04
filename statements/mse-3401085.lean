import Mathlib

/-!
# yⁿ = 2xⁿ has no solution in positive integers for n ≥ 2

The question asks to prove that for `n ≥ 2` the equation `yⁿ = 2xⁿ` has no solution in nonzero whole numbers.
Formalized here for naturals `x, y > 0`.

Source: https://math.stackexchange.com/questions/3401085
-/

namespace OMA.S_mse_3401085

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℕ, 0 < x → 0 < y → y ^ n ≠ 2 * x ^ n := by
  sorry

end OMA.S_mse_3401085
