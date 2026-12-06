import Mathlib

/-!
# lim_{x→0⁺} x³/|x| = 0

The question: prove `lim_{x→0⁺} x³/|x| = 0`. Stated as a limit along the right neighbourhood filter of `0`. For `x > 0`, `|x| = x` and `x³/|x| = x²`, and `x² → 0` by continuity.

Source: https://math.stackexchange.com/questions/1313847
-/

namespace OMA.S_mse_1313847

theorem main : Filter.Tendsto (fun x : ℝ => x ^ 3 / |x|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mse_1313847
