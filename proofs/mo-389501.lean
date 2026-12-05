import OMAStatements.S_mo_389501
import Mathlib
open OMA.S_mo_389501 in
theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  intro e₁ e₂ e₄ h
  simp only [e₁, e₂, e₄, om, qmul, qs, qa, qc, Prod.mk.injEq] at h
  norm_num at h
