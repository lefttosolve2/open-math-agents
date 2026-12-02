import Mathlib

/-!
# The complement of a cartesian product

The question asks how to prove a statement about the complement of a cartesian product.
Formalized here: `(A × B)ᶜ = (Aᶜ × univ) ∪ (univ × Bᶜ)`.

Source: https://math.stackexchange.com/questions/1179539
-/

namespace OMA.S_mse_1179539

theorem main : ∀ (α β : Type) (A : Set α) (B : Set β), (A ×ˢ B)ᶜ = (Aᶜ ×ˢ (Set.univ : Set β)) ∪ ((Set.univ : Set α) ×ˢ Bᶜ) := by
  sorry

end OMA.S_mse_1179539
