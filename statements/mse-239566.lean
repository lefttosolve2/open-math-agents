import Mathlib

/-!
# A subset of a finite set is finite

The question asks for a proof that a subset of a finite set is finite.
Formalized here: for sets `A ⊆ B` of a type `α` with `B` finite, `A` is finite.

Source: https://math.stackexchange.com/questions/239566
-/

namespace OMA.S_mse_239566

theorem main : ∀ (α : Type) (A B : Set α), B.Finite → A ⊆ B → A.Finite := by
  sorry

end OMA.S_mse_239566
