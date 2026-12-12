import OMAStatements.S_mo_297439

open OMA.S_mo_297439

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring
