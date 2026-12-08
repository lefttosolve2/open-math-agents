import OMAStatements.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hD : 0 < 1 - x^2 - y^2 := by linarith
  have hD' := hD.ne'
  field_simp
  ring
