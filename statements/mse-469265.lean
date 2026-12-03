import Mathlib

/-!
# If A ⊆ B ∪ C and B ⊆ A ∪ C then A \ B ⊆ C

The question asks for a proof that `A ⊆ B ∪ C` and `B ⊆ A ∪ C` imply `A \ B ⊆ C`.
Formalized here: that implication for sets.

Source: https://math.stackexchange.com/questions/469265
-/

namespace OMA.S_mse_469265

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ B ∪ C → B ⊆ A ∪ C → A \ B ⊆ C := by
  sorry

end OMA.S_mse_469265
