import Mathlib

/-!
# (1 − cos x)/sin x = tan(x/2)

The question: prove `(1 − cos x)/sin x = tan(x/2)`. Formalized with the hypothesis `sin x ≠ 0`, where the left side is defined. With `x = 2t`, `1 − cos 2t = 2 sin² t` and `sin 2t = 2 sin t cos t`, so the left side is `sin t / cos t`.

Source: https://math.stackexchange.com/questions/440457
-/

namespace OMA.S_mse_440457

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → (1 - Real.cos x) / Real.sin x = Real.tan (x / 2) := by
  sorry

end OMA.S_mse_440457
