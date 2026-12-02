import Mathlib

/-!
# (A ∩ C) ∪ (B ∩ D) ⊆ (A ∪ B) ∩ (C ∪ D)

The question asks: to prove `(A ∩ C) ∪ (B ∩ D) ⊆ (A ∪ B) ∩ (C ∪ D)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/494484
-/

namespace OMA.S_mse_494484

theorem main : ∀ (α : Type) (A B C D : Set α), (A ∩ C) ∪ (B ∩ D) ⊆ (A ∪ B) ∩ (C ∪ D) := by
  sorry

end OMA.S_mse_494484
