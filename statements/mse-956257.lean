import Mathlib

/-!
# A = B iff A is a subset of B and B is a subset of A

The question asks for a proof that `A = B` if and only if `A ⊆ B` and `B ⊆ A`.
Formalized here: that equivalence for sets.

Source: https://math.stackexchange.com/questions/956257
-/

namespace OMA.S_mse_956257

theorem main : ∀ (α : Type) (A B : Set α), A = B ↔ A ⊆ B ∧ B ⊆ A := by
  sorry

end OMA.S_mse_956257
