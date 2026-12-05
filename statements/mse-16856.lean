import Mathlib

/-!
# If A is a subset of B then the complement of B is a subset of the complement of A

The question asks for a proof that `A ⊂ B` implies `B' ⊂ A'`.
Formalized here: if `A ⊆ B` then `Bᶜ ⊆ Aᶜ`.

Source: https://math.stackexchange.com/questions/16856
-/

namespace OMA.S_mse_16856

theorem main : ∀ (α : Type) (A B : Set α), A ⊆ B → Bᶜ ⊆ Aᶜ := by
  sorry

end OMA.S_mse_16856
