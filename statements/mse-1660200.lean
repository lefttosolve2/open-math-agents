import Mathlib

/-!
# X subset of A implies X intersect B subset of A

The question asks for a check of the proof that `X ⊆ A` gives `X ∩ B ⊆ A`.
Formalized here: for sets `X A B`, `X ⊆ A → X ∩ B ⊆ A`.

Source: https://math.stackexchange.com/questions/1660200
-/

namespace OMA.S_mse_1660200

theorem main : ∀ (α : Type) (X A B : Set α), X ⊆ A → X ∩ B ⊆ A := by
  sorry

end OMA.S_mse_1660200
