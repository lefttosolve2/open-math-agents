import Mathlib

/-!
# The distance function to a set is continuous

The question asks for a proof that for any subset `S` of `ℝ`, `d_S(x) = d(x, S)` is continuous.
Formalized here: `x ↦ Metric.infDist x S` is continuous.

Source: https://math.stackexchange.com/questions/1894378
-/

namespace OMA.S_mse_1894378

theorem main : ∀ S : Set ℝ, Continuous (fun x : ℝ => Metric.infDist x S) := by
  sorry

end OMA.S_mse_1894378
