import Mathlib

/-!
# The additive group of a field of characteristic 0 is not cyclic

The question asks for a proof that the additive group of a field of characteristic `0` is not cyclic.
Formalized here: for a field `K` with `CharZero K`, `K` is not an additively cyclic group.

Source: https://math.stackexchange.com/questions/1047024
-/

namespace OMA.S_mse_1047024

theorem main : ∀ (K : Type) [Field K] [CharZero K], ¬ IsAddCyclic K := by
  sorry

end OMA.S_mse_1047024
