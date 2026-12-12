import Mathlib

/-!
# For all real x, if x > 4 then x^2 > 9

The question asks whether `x > 4` implies `x^2 > 9` for real `x`.
Formalized here: for every real `x`, `x > 4` implies `x ^ 2 > 9`.

Source: https://math.stackexchange.com/questions/3021705
-/

namespace OMA.S_mse_3021705

theorem main : ∀ x : ℝ, x > 4 → x ^ 2 > 9 := by
  sorry

end OMA.S_mse_3021705
