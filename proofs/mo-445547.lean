import OMAStatements.S_mo_445547

namespace OMA.P_mo_445547

theorem solution : type_of% @OMA.S_mo_445547.main := by
  intro n t hinj
  have hdet : (Matrix.vandermonde t).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

end OMA.P_mo_445547

theorem OMA.solution : type_of% @OMA.S_mo_445547.main :=
  OMA.P_mo_445547.solution
