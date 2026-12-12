import Mathlib

/-!
# |x| ≤ a iff -a ≤ x ≤ a

The question asks for the best argument for `|x| ≤ a ↔ -a ≤ x ≤ a`.
Formalized here: for real `a, x`.

Source: https://math.stackexchange.com/questions/1035964
-/

namespace OMA.S_mse_1035964

theorem main : ∀ a x : ℝ, |x| ≤ a ↔ (-a ≤ x ∧ x ≤ a) := by
  sorry

end OMA.S_mse_1035964
