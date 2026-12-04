import OMAStatements.S_mo_269498

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  exact ⟨by simp, by simp [Matrix.trace_one], fun n => orderOf_one⟩
