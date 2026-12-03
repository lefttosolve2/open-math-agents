import Mathlib

/-!
# The empty set is a subset of every set

The question asks to prove that the null set is a subset of a set `A`.
Formalized here: for any set `A : Set α`, `∅ ⊆ A`.

Source: https://math.stackexchange.com/questions/430239
-/

namespace OMA.S_mse_430239

theorem main : ∀ (α : Type) (A : Set α), (∅ : Set α) ⊆ A := by
  sorry

end OMA.S_mse_430239
