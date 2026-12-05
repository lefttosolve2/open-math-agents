import Mathlib

/-!
# A ⊆ C and B ⊆ C imply A ∪ B ⊆ C

The question asks: to show formally that `A ⊆ C` and `B ⊆ C` give `A ∪ B ⊆ C`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/567389
-/

namespace OMA.S_mse_567389

theorem main : ∀ (α : Type) (A B C : Set α), A ⊆ C → B ⊆ C → A ∪ B ⊆ C := by
  sorry

end OMA.S_mse_567389
