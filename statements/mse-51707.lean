import Mathlib

/-!
# ln(cos x)/x → 0 as x → 0⁺

The question: compute `lim_{x→0⁺} ln(cos x)/x`. The limit is `0`. Since `ln(cos 0) = 0`, the quotient is the difference quotient of `x ↦ ln(cos x)` at `0`, whose derivative there is `−sin 0/cos 0 = 0`.

Source: https://math.stackexchange.com/questions/51707
-/

namespace OMA.S_mse_51707

theorem main : Filter.Tendsto (fun x : ℝ => Real.log (Real.cos x) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mse_51707
