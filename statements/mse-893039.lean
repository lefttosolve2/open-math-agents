import Mathlib

/-!
# ln x / x → −∞ as x → 0⁺

The question: show that `ln x / x → −∞` as `x → 0⁺`. Write `ln x / x = ln x · x⁻¹` with `ln x → −∞` and `x⁻¹ → +∞`.

Source: https://math.stackexchange.com/questions/893039
-/

namespace OMA.S_mse_893039

theorem main : Filter.Tendsto (fun x : ℝ => Real.log x / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  sorry

end OMA.S_mse_893039
