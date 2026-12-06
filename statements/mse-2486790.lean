import Mathlib

/-!
# f(x) = sin(1/x) for x ≠ 0, f(0) = 0, is not continuous on ℝ

The question: `f : ℝ → ℝ`, `f(x) = sin(1/x)` for `x ≠ 0` and `f(0) = 0`; show `f` is discontinuous. Along `xₙ = 1/(π/2 + 2πn) → 0` the values are `f(xₙ) = 1`, while `f(0) = 0`.

Source: https://math.stackexchange.com/questions/2486790
-/

namespace OMA.S_mse_2486790

theorem main : ¬ Continuous (fun x : ℝ => if x = 0 then 0 else Real.sin (1 / x)) := by
  sorry

end OMA.S_mse_2486790
