import Mathlib

/-!
# x/(x − 1) → +∞ as x → 1⁺

The question: prove `lim_{x→1⁺} x/(x − 1) = +∞`. For `x > 1`, `x/(x − 1) ≥ 1/(x − 1)`, and `1/(x − 1) → +∞` as `x − 1 → 0⁺`.

Source: https://math.stackexchange.com/questions/2384941
-/

namespace OMA.S_mse_2384941

theorem main : Filter.Tendsto (fun x : ℝ => x / (x - 1)) (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  sorry

end OMA.S_mse_2384941
