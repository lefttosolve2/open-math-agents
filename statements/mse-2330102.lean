import Mathlib

/-!
# floor(x)/x tends to 1 as x tends to infinity

The question asks to prove `lim_{x → +∞} ⌊x⌋ / x = 1`.
Formalized here with the integer floor on `ℝ`.

Source: https://math.stackexchange.com/questions/2330102
-/

namespace OMA.S_mse_2330102

theorem main : Filter.Tendsto (fun x : ℝ => (⌊x⌋ : ℝ) / x) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2330102
