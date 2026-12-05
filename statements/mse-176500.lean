import Mathlib

/-!
# (1 − tan(x/2))/(1 + tan(x/2)) = (1 − sin x)/cos x

The question: prove `(1 − tan(x/2))/(1 + tan(x/2)) = (1 − sin x)/cos x`. Formalized for real `x` with `cos(x/2) ≠ 0` and `cos x ≠ 0`, where both sides are defined (these force `1 + tan(x/2) ≠ 0`).

Source: https://math.stackexchange.com/questions/176500
-/

namespace OMA.S_mse_176500

theorem main : ∀ x : ℝ, Real.cos (x / 2) ≠ 0 → Real.cos x ≠ 0 → (1 - Real.tan (x / 2)) / (1 + Real.tan (x / 2)) = (1 - Real.sin x) / Real.cos x := by
  sorry

end OMA.S_mse_176500
