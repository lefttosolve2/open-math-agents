import Mathlib

/-!
# [not P and (P or Q)] implies Q is a tautology

The question asks how to prove without truth tables that `[¬P ∧ (P ∨ Q)] → Q` is a tautology.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/554593
-/

namespace OMA.S_mse_554593

theorem main : ∀ P Q : Prop, (¬P ∧ (P ∨ Q)) → Q := by
  sorry

end OMA.S_mse_554593
