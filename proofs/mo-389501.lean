import OMAStatements.S_mo_389501
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  intro e₁ e₂ e₄ h
  simp [e₁, e₂, e₄, OMA.S_mo_389501.om, OMA.S_mo_389501.qmul, OMA.S_mo_389501.qc, OMA.S_mo_389501.qs, OMA.S_mo_389501.qa] at h
  norm_num at h
