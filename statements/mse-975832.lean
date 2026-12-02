import Mathlib

/-!
# Proving a tautology

The question asks: whether `¬(p → q) → p` is a tautology.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/975832
-/

namespace OMA.S_mse_975832

theorem main : ∀ p q : Prop, ¬ (p → q) → p := by
  sorry

end OMA.S_mse_975832
