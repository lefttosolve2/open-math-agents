import Mathlib

/-!
# The limit of x² - 1 as x → 0 is -1

The question asks for a proof that `lim_{x→0} (x² − 1) = −1`.
Formalized here: `x ↦ x² − 1` tends to `−1` as `x → 0`.

Source: https://math.stackexchange.com/questions/803280
-/

namespace OMA.S_mse_803280

theorem main : Filter.Tendsto (fun x : ℝ => x ^ 2 - 1) (nhds 0) (nhds (-1)) := by
  sorry

end OMA.S_mse_803280
