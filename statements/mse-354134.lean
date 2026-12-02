import Mathlib

/-!
# Negation of A ⊆ B

The question asks: what the negation of `A ⊆ B` is.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/354134
-/

namespace OMA.S_mse_354134

theorem main : ∀ (α : Type) (A B : Set α), ¬ A ⊆ B ↔ ∃ x, x ∈ A ∧ x ∉ B := by
  sorry

end OMA.S_mse_354134
