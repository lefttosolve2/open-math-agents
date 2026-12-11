import Mathlib

/-!
# A ∩ B ⊆ C iff A ⊆ Bᶜ ∪ C

The question asks: to prove `A ∩ B ⊆ C ⇔ A ⊆ B̄ ∪ C`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1268047
-/

namespace OMA.S_mse_1268047

theorem main : ∀ (α : Type) (A B C : Set α), A ∩ B ⊆ C ↔ A ⊆ Bᶜ ∪ C := by
  sorry

end OMA.S_mse_1268047
