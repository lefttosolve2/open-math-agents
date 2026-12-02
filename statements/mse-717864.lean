import Mathlib

/-!
# A ⊆ B, A ∩ B^c = ∅ and A^c ∪ B = U are equivalent

The question asks for a proof that `A ⊆ B`, `A ∩ Bᶜ = ∅` and `Aᶜ ∪ B = U` are equivalent.
Formalized here: `A ⊆ B` is equivalent to each of the other two statements.

Source: https://math.stackexchange.com/questions/717864
-/

namespace OMA.S_mse_717864

theorem main : ∀ (α : Type) (A B : Set α), (A ⊆ B ↔ A ∩ Bᶜ = ∅) ∧ (A ⊆ B ↔ Aᶜ ∪ B = Set.univ) := by
  sorry

end OMA.S_mse_717864
