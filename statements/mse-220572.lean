import Mathlib

/-!
# The union of powersets is contained in the powerset of the union

The question asks for a proof that `P(A) ∪ P(B) ⊆ P(A ∪ B)`.
Formalized here: for sets `A B` in a type, `A.powerset ∪ B.powerset ⊆ (A ∪ B).powerset`.

Source: https://math.stackexchange.com/questions/220572
-/

namespace OMA.S_mse_220572

theorem main : ∀ (α : Type) (A B : Set α), A.powerset ∪ B.powerset ⊆ (A ∪ B).powerset := by
  sorry

end OMA.S_mse_220572
