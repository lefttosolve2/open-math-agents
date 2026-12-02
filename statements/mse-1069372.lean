import Mathlib

/-!
# A is a subset of B iff every subset of A is a subset of B

The question asks for a proof that `A ⊆ B` iff every subset of `A` is a subset of `B`.
Formalized here: that equivalence for sets.

Source: https://math.stackexchange.com/questions/1069372
-/

namespace OMA.S_mse_1069372

theorem main : ∀ (α : Type) (A B : Set α), A ⊆ B ↔ ∀ S : Set α, S ⊆ A → S ⊆ B := by
  sorry

end OMA.S_mse_1069372
