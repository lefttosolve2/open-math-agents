import OMAStatements.S_mo_265544
import Mathlib

/-!
This is the first supplement to quadratic reciprocity, available in Mathlib as
`ZMod.exists_sq_eq_neg_one_iff` once the prime is registered as a `Fact`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  have _ : Fact p.Prime := ⟨hp⟩
  exact ZMod.exists_sq_eq_neg_one_iff
