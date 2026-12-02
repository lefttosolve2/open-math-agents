import Mathlib

/-!
# lim_{x → 0} 1/cos x = 1

The question asks for a proof of `lim_{x → 0} 1/cos x = 1` from the definition.
Formalized here: `1 / cos x` tends to `1` as `x → 0`.

Source: https://math.stackexchange.com/questions/2495740
-/

namespace OMA.S_mse_2495740

theorem main : Filter.Tendsto (fun x : ℝ => 1 / Real.cos x) (nhds 0) (nhds 1) := by
  sorry

end OMA.S_mse_2495740
