import Mathlib

/-!
# k^7/7 + k^5/5 + 2k^3/3 - k/105 is an integer

The question asks to prove that `k^7/7 + k^5/5 + 2k^3/3 - k/105` is an integer.
Formalized here for every integer `k`, with the expression evaluated in the rationals.

Source: https://math.stackexchange.com/questions/4203071
-/

namespace OMA.S_mse_4203071

theorem main : ∀ k : ℤ, ∃ m : ℤ, (k : ℚ) ^ 7 / 7 + (k : ℚ) ^ 5 / 5 + 2 * (k : ℚ) ^ 3 / 3 - (k : ℚ) / 105 = m := by
  sorry

end OMA.S_mse_4203071
