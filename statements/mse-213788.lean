import Mathlib

/-!
# (1 + sin x)/cos x = (1 + sin x + cos x)/(1 − sin x + cos x)

The question: prove `(1 + sin x)/cos x = (1 + sin x + cos x)/(1 − sin x + cos x)`. Both denominators are assumed nonzero. Cross-multiplying, `(1 + sin x)(1 − sin x + cos x) − (1 + sin x + cos x) cos x = 1 − sin²x − cos²x = 0`.

Source: https://math.stackexchange.com/questions/213788
-/

namespace OMA.S_mse_213788

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → 1 - Real.sin x + Real.cos x ≠ 0 → (1 + Real.sin x) / Real.cos x = (1 + Real.sin x + Real.cos x) / (1 - Real.sin x + Real.cos x) := by
  sorry

end OMA.S_mse_213788
