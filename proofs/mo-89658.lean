import OMAStatements.S_mo_89658

theorem OMA.solution : type_of% @OMA.S_mo_89658.main := by
  intro m n A j
  rw [Matrix.mulVec_single_one]
  exact funext_iff
