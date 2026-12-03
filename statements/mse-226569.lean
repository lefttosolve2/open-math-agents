import Mathlib

/-!
# Equality in the triangle inequality for two reals

The question asks to show `|a+b| = |a| + |b|` holds iff both numbers are nonnegative or both nonpositive (this includes the case where one is zero).
Formalized here as an iff for real `a b`.

Source: https://math.stackexchange.com/questions/226569
-/

namespace OMA.S_mse_226569

theorem main : ∀ a b : ℝ, |a + b| = |a| + |b| ↔ ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) := by
  sorry

end OMA.S_mse_226569
