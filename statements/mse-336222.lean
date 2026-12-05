import Mathlib

/-!
# From ¬∀x P(x) to ∃x ¬P(x)

The question asks how to prove `∃x ¬P(x)` from `¬∀x P(x)`.
Formalized here: that implication for a predicate on any type.

Source: https://math.stackexchange.com/questions/336222
-/

namespace OMA.S_mse_336222

theorem main : ∀ (α : Type) (P : α → Prop), ¬ (∀ x, P x) → ∃ x, ¬ P x := by
  sorry

end OMA.S_mse_336222
