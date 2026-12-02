import Mathlib

/-!
# The empty set is a subset of every set

The question asks for a proof that the empty set is a subset of every set.
Formalized here: `∅ ⊆ A` for every set `A`.

Source: https://math.stackexchange.com/questions/1411487
-/

namespace OMA.S_mse_1411487

theorem main : ∀ (α : Type) (A : Set α), (∅ : Set α) ⊆ A := by
  sorry

end OMA.S_mse_1411487
