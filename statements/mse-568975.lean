import Mathlib

/-!
# There is no ring homomorphism ℂ → ℝ × ℝ

The question: prove or disprove that there exists a ring homomorphism `φ : ℂ → ℝ × ℝ`. There is none (for unital ring homomorphisms): `φ(i)² = φ(−1) = (−1, −1)`, so the first coordinate of `φ(i)` would be a real number with square `−1`.

Source: https://math.stackexchange.com/questions/568975
-/

namespace OMA.S_mse_568975

theorem main : ∀ φ : ℂ →+* ℝ × ℝ, False := by
  sorry

end OMA.S_mse_568975
