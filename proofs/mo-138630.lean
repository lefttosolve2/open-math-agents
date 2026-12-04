import OMAStatements.S_mo_138630

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have h1 : 0 < 1 - u := by linarith
  have h1' := h1.ne'
  have hu' := hu.ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring
