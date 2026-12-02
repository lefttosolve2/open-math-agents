import Mathlib

/-!
# Two sets are disjoint iff one is contained in the complement of the other

The question asks for a proof that two sets are disjoint if and only if one is contained in the complement
of the other.
Formalized here: `A ∩ B = ∅ ↔ A ⊆ Bᶜ`.

Source: https://math.stackexchange.com/questions/977446
-/

namespace OMA.S_mse_977446

theorem main : ∀ (α : Type) (A B : Set α), A ∩ B = ∅ ↔ A ⊆ Bᶜ := by
  sorry

end OMA.S_mse_977446
