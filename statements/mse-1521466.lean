import Mathlib

/-!
# tan(π/4 − a/2) = sec a − tan a

The question: is `tan(π/4 − a/2) = sec a − tan a` a valid identity, and how is it proved? Stated for real `a` with `cos a ≠ 0`, where the right side is defined. With `θ = π/4 − a/2`, `a = π/2 − 2θ`, so `sin a = cos 2θ` and `cos a = sin 2θ`, and `sec a − tan a = (1 − cos 2θ)/sin 2θ = 2 sin²θ/(2 sin θ cos θ) = tan θ`.

Source: https://math.stackexchange.com/questions/1521466
-/

namespace OMA.S_mse_1521466

theorem main : ∀ a : ℝ, Real.cos a ≠ 0 → Real.tan (Real.pi / 4 - a / 2) = 1 / Real.cos a - Real.tan a := by
  sorry

end OMA.S_mse_1521466
