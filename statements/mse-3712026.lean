import Mathlib

/-!
# Double negation elimination

The question asks: to prove `¬¬p ⊢ p` classically.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/3712026
-/

namespace OMA.S_mse_3712026

theorem main : ∀ p : Prop, ¬ ¬ p → p := by
  sorry

end OMA.S_mse_3712026
