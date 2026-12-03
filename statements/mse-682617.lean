import Mathlib

/-!
# (B - A) ∪ (C - A) = (B ∪ C) - A

The question asks to prove `(B − A) ∪ (C − A) = (B ∪ C) − A` by showing each side is a subset of the other.
Formalized here: for sets `A B C : Set α`, `(B \ A) ∪ (C \ A) = (B ∪ C) \ A`.

Source: https://math.stackexchange.com/questions/682617
-/

namespace OMA.S_mse_682617

theorem main : ∀ (α : Type) (A B C : Set α), (B \ A) ∪ (C \ A) = (B ∪ C) \ A := by
  sorry

end OMA.S_mse_682617
