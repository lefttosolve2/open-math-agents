import Mathlib

/-!
# |x − a₁| + |x − a₂| + |x − a₃| ≥ a₃ − a₁, with equality exactly at x = a₂

The question asks to prove that `|x − a₁| + |x − a₂| + |x − a₃| ≥ a₃ − a₁` for `a₁ < a₂ < a₃`, and to determine the condition for equality.
Formalized here for real numbers; equality holds exactly when `x = a₂`.

Source: https://math.stackexchange.com/questions/1725476
-/

namespace OMA.S_mse_1725476

theorem main : ∀ a₁ a₂ a₃ x : ℝ, a₁ < a₂ → a₂ < a₃ → (|x - a₁| + |x - a₂| + |x - a₃| ≥ a₃ - a₁ ∧ (|x - a₁| + |x - a₂| + |x - a₃| = a₃ - a₁ ↔ x = a₂)) := by
  sorry

end OMA.S_mse_1725476
