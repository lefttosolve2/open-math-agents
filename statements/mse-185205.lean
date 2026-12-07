import Mathlib

/-!
# csc θ/cot θ − cot θ/csc θ = tan θ sin θ

The question: prove `csc θ/cot θ − cot θ/csc θ = tan θ sin θ`. Both sides need `sin θ ≠ 0` and `cos θ ≠ 0`, which are assumed; `csc θ` is written `1 / sin θ`. The left side is `1/cos θ − cos θ = (sin²θ + cos²θ)/cos θ − cos θ = sin²θ/cos θ`.

Source: https://math.stackexchange.com/questions/185205
-/

namespace OMA.S_mse_185205

theorem main : ∀ θ : ℝ, Real.sin θ ≠ 0 → Real.cos θ ≠ 0 → (1 / Real.sin θ) / Real.cot θ - Real.cot θ / (1 / Real.sin θ) = Real.tan θ * Real.sin θ := by
  sorry

end OMA.S_mse_185205
