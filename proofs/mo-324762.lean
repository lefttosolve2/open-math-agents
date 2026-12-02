import OMAStatements.S_mo_324762
import Mathlib

open OMA.S_mo_324762 in
theorem OMA.solution : type_of% @OMA.S_mo_324762.main := by
  intro A _ B I
  have h : RingHom.ker ((Ideal.Quotient.mk I).comp B.subtype) = I.comap B.subtype := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact ⟨(Ideal.quotEquivOfEq h.symm).trans (RingHom.quotientKerEquivRange _)⟩
