import Mathlib

/-!
# sin x/(1 − cos x) = (1 + cos x)/sin x

The question: prove the identity `sin x/(1 − cos x) = (1 + cos x)/sin x`. Formalized with the hypothesis `sin x ≠ 0`, which also makes `1 − cos x ≠ 0`. Cross-multiplying gives `sin² x = 1 − cos² x`.

Source: https://math.stackexchange.com/questions/510016
-/

namespace OMA.S_mse_510016

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.sin x / (1 - Real.cos x) = (1 + Real.cos x) / Real.sin x := by
  sorry

end OMA.S_mse_510016
