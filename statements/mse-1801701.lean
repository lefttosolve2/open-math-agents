import Mathlib

/-!
# lim_{x → 2} (4x² - 1) = 15

The question asks for a proof that `lim_{x → 2} 4x² - 1 = 15`.
Formalized here: the function tends to `15` as `x → 2`.

Source: https://math.stackexchange.com/questions/1801701
-/

namespace OMA.S_mse_1801701

theorem main : Filter.Tendsto (fun x : ℝ => 4 * x ^ 2 - 1) (nhds 2) (nhds 15) := by
  sorry

end OMA.S_mse_1801701
