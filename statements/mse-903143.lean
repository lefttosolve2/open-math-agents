import Mathlib

/-!
# sin(x + h)cos x − cos(x + h)sin x = sin h

The question: show `sin(x + h)·cos x − cos(x + h)·sin x = sin h` using trigonometry only. The left side is the subtraction formula `sin(a − b)` with `a = x + h`, `b = x`.

Source: https://math.stackexchange.com/questions/903143
-/

namespace OMA.S_mse_903143

theorem main : ∀ x h : ℝ, Real.sin (x + h) * Real.cos x - Real.cos (x + h) * Real.sin x = Real.sin h := by
  sorry

end OMA.S_mse_903143
