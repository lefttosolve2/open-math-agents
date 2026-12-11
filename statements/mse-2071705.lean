import Mathlib

/-!
# De Morgan's laws for sets

The question asks for a proof of De Morgan's law.
Formalized here: `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ` and `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`.

Source: https://math.stackexchange.com/questions/2071705
-/

namespace OMA.S_mse_2071705

theorem main : ∀ (α : Type) (A B : Set α), (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ ∧ (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  sorry

end OMA.S_mse_2071705
