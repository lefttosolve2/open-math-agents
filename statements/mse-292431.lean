import Mathlib

/-!
# Number of partial functions between two finite sets

The question asks whether the number of partial functions `A → B` is `(1 + |B|)^|A|`.
Formalized here: partial functions are modelled as functions `A → Option B`; for finite `A, B` there are `(card B + 1) ^ card A` of them.

Source: https://math.stackexchange.com/questions/292431
-/

namespace OMA.S_mse_292431

theorem main : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B], Fintype.card (A → Option B) = (Fintype.card B + 1) ^ Fintype.card A := by
  sorry

end OMA.S_mse_292431
