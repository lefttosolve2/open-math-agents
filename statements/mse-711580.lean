import Mathlib

/-!
# tan²θ · sin²θ = tan²θ − sin²θ

The question: prove that `tan²θ sin²θ = tan²θ − sin²θ`. Stated where `tan θ` is defined: `cos θ ≠ 0`. With `t = sin²θ/cos²θ`, `t sin²θ = t(1 − cos²θ) = t − sin²θ`.

Source: https://math.stackexchange.com/questions/711580
-/

namespace OMA.S_mse_711580

theorem main : ∀ θ : ℝ, Real.cos θ ≠ 0 → Real.tan θ ^ 2 * Real.sin θ ^ 2 = Real.tan θ ^ 2 - Real.sin θ ^ 2 := by
  sorry

end OMA.S_mse_711580
