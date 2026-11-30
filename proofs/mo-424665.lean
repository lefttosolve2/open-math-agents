import OMAStatements.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  refine ⟨id, fun x => by simp only [id]; ring, by decide⟩
