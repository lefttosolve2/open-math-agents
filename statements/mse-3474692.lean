import Mathlib

/-!
# De Morgan's rule for the complement of a union

The question asks for a proof of De Morgan's rule `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`.
Formalized here: that equality of sets.

Source: https://math.stackexchange.com/questions/3474692
-/

namespace OMA.S_mse_3474692

theorem main : ∀ (α : Type) (A B : Set α), (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  sorry

end OMA.S_mse_3474692
