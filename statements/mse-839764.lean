import Mathlib

/-!
# Transitivity of ⊆

The question asks: to show that `A ⊆ B` and `B ⊆ C` give `A ⊆ C`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/839764
-/

namespace OMA.S_mse_839764

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ B → B ⊆ C → A ⊆ C := by
  sorry

end OMA.S_mse_839764
