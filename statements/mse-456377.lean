import Mathlib

/-!
# A is a subset of B iff A union B = B

The question asks for a proof that `A ⊆ B ⇔ A ∪ B = B`.
Formalized here: that equivalence for sets.

Source: https://math.stackexchange.com/questions/456377
-/

namespace OMA.S_mse_456377

theorem main : ∀ (α : Type) (A B : Set α), A ⊆ B ↔ A ∪ B = B := by
  sorry

end OMA.S_mse_456377
