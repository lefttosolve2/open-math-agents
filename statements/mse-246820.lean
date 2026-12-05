import Mathlib

/-!
# 1/cos θ − cos θ = sin θ tan θ

The question: prove the trigonometric identity `1/cos θ − cos θ ≡ sin θ tan θ`. Formalized for real `θ` with `cos θ ≠ 0`, where both sides are defined.

Source: https://math.stackexchange.com/questions/246820
-/

namespace OMA.S_mse_246820

theorem main : ∀ θ : ℝ, Real.cos θ ≠ 0 → 1 / Real.cos θ - Real.cos θ = Real.sin θ * Real.tan θ := by
  sorry

end OMA.S_mse_246820
