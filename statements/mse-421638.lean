import Mathlib

/-!
# For any two sets one injects into the other

The question asks for a proof that for any sets `A` and `B`, `(A ≤ B) ∨ (B ≤ A)`, where `A ≤ B` means there is an injection `A → B`.
Formalized here: for types `α β`, there is an embedding `α ↪ β` or an embedding `β ↪ α`.

Source: https://math.stackexchange.com/questions/421638
-/

namespace OMA.S_mse_421638

theorem main : ∀ (α β : Type), Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := by
  sorry

end OMA.S_mse_421638
