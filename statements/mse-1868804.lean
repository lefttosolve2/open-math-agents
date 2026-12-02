import Mathlib

/-!
# lim x sin(1/x) = 0 as x → 0

The question asks how to prove `lim_{x→0} x sin(1/x) = 0`.
Formalized here: the function `x ↦ x * sin (1 / x)` tends to `0` along the punctured neighbourhood of `0`.

Source: https://math.stackexchange.com/questions/1868804
-/

namespace OMA.S_mse_1868804

theorem main : Filter.Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_1868804
