import Mathlib

/-!
# If |x − 3| > 3 then x² > 6x

The question asks to prove that for every real number `x`, if `|x − 3| > 3` then `x² > 6x`.

Source: https://math.stackexchange.com/questions/2400047
-/

namespace OMA.S_mse_2400047

theorem main : ∀ x : ℝ, |x - 3| > 3 → x ^ 2 > 6 * x := by
  sorry

end OMA.S_mse_2400047
