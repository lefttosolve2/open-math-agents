import Mathlib

/-!
# arctan(x)/x → 1 as x → 0⁺

The question: prove `lim_{x→0⁺} arctan(x)/x = 1`. The limit is taken from the right, as asked. It is the derivative of `arctan` at `0`, namely `1/(1 + 0²) = 1`.

Source: https://math.stackexchange.com/questions/121721
-/

namespace OMA.S_mse_121721

theorem main : Filter.Tendsto (fun x : ℝ => Real.arctan x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  sorry

end OMA.S_mse_121721
