import Mathlib

/-!
# Every subset of a finite set is finite

The question asks for a correct proof that every subset of a finite set is finite.
Formalized here: for sets `A B` with `B` finite and `A ⊆ B`, `A` is finite.

Source: https://math.stackexchange.com/questions/1771885
-/

namespace OMA.S_mse_1771885

theorem main : ∀ (α : Type) (A B : Set α), B.Finite → A ⊆ B → A.Finite := by
  sorry

end OMA.S_mse_1771885
