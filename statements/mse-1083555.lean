import Mathlib

/-!
# |x| ≤ c iff -c ≤ x ≤ c

The question asks to prove `|x| ≤ c ⟺ -c ≤ x ≤ c`.
Formalized here for real `x c`.

Source: https://math.stackexchange.com/questions/1083555
-/

namespace OMA.S_mse_1083555

theorem main : ∀ x c : ℝ, |x| ≤ c ↔ (-c ≤ x ∧ x ≤ c) := by
  sorry

end OMA.S_mse_1083555
