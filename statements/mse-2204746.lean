import Mathlib

/-!
# -3x^2 + 6x + 2 is O(x^2)

The question asks for a proof that `f(x) = -3x^2 + 6x + 2` is `O(x^2)`.
Formalized here: `f =O[atTop] (fun x => x ^ 2)` on the reals.

Source: https://math.stackexchange.com/questions/2204746
-/

namespace OMA.S_mse_2204746

theorem main : (fun x : ℝ => -3 * x ^ 2 + 6 * x + 2) =O[Filter.atTop] (fun x : ℝ => x ^ 2) := by
  sorry

end OMA.S_mse_2204746
