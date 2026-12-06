import OMAStatements.S_mo_265544
import Mathlib

/-!
# Proof of MO 265544: Quadratic residue criterion for -1 modulo p

Direct application of `ZMod.exists_sq_eq_neg_one_iff`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  simpa [IsSquare, sq, eq_comm] using (ZMod.exists_sq_eq_neg_one_iff (p := p))
