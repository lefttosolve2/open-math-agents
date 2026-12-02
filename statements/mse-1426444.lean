import Mathlib

/-!
# (A ∩ B) ∪ C = A ∩ (B ∪ C) iff C is a subset of A

The question asks for a proof that `(A ∩ B) ∪ C = A ∩ (B ∪ C)` holds iff `C ⊆ A`.
Formalized here: that equivalence for sets.

Source: https://math.stackexchange.com/questions/1426444
-/

namespace OMA.S_mse_1426444

theorem main : ∀ (α : Type) (A B C : Set α), (A ∩ B) ∪ C = A ∩ (B ∪ C) ↔ C ⊆ A := by
  sorry

end OMA.S_mse_1426444
