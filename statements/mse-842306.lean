import Mathlib

/-!
# n(A - B) = n(A) - n(A intersect B)

The question asks for a proof that `n(A − B) = n(A) − n(A ∩ B)` for finite sets.
Formalized here: that equality of cardinalities of finsets.

Source: https://math.stackexchange.com/questions/842306
-/

namespace OMA.S_mse_842306

theorem main : ∀ (α : Type) [DecidableEq α] (A B : Finset α), (A \ B).card = A.card - (A ∩ B).card := by
  sorry

end OMA.S_mse_842306
