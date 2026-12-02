import Mathlib

/-!
# f(x) = -3x + 4 is a bijection of the reals

The question asks to show that `f(x) = -3x + 4` is bijective from `R` to `R`.
Formalized here: `fun x => -3 * x + 4` is bijective on `ℝ`.

Source: https://math.stackexchange.com/questions/1237329
-/

namespace OMA.S_mse_1237329

theorem main : Function.Bijective (fun x : ℝ => -3 * x + 4) := by
  sorry

end OMA.S_mse_1237329
