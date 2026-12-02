import Mathlib

/-!
# (A ∩ B) ∪ C = A ∩ (B ∪ C) iff C ⊆ A

The question asks: to prove `((A ∩ B) ∪ C = A ∩ (B ∪ C)) ⇔ (C ⊆ A)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/3793917
-/

namespace OMA.S_mse_3793917

theorem main : ∀ (α : Type) (A B C : Set α), ((A ∩ B) ∪ C = A ∩ (B ∪ C)) ↔ C ⊆ A := by
  sorry

end OMA.S_mse_3793917
