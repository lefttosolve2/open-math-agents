import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  constructor
  · have h := (hasDerivAt_const (0 : ℝ) (n : ℝ)).div
      ((hasDerivAt_id (0 : ℝ)).const_add r) (by simpa using hr.ne')
    exact h.congr_deriv (by simp only [id_eq]; ring)
  · intro u hru
    field_simp [hr.ne', hru]
    ring
