import OMAStatements.S_mo_445547

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  have hdet : (Matrix.vandermonde t).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  exact hli
