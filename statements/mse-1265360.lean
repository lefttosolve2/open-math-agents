import Mathlib

/-!
# A subset of B iff B' subset of A'

The question asks for a proof that `A ⊆ B` iff `B' ⊆ A'` (complements).
Formalized here: for sets `A B`, `A ⊆ B ↔ Bᶜ ⊆ Aᶜ`.

Source: https://math.stackexchange.com/questions/1265360
-/

namespace OMA.S_mse_1265360

theorem main : ∀ (α : Type) (A B : Set α), A ⊆ B ↔ Bᶜ ⊆ Aᶜ := by
  sorry

end OMA.S_mse_1265360
