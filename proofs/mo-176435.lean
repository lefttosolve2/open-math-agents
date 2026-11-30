import OMAStatements.S_mo_176435

theorem OMA.solution : type_of% @OMA.S_mo_176435.main := by
  refine ⟨id, fun _ => 1, fun t => ⟨hasDerivAt_id t, hasDerivAt_const t 1⟩, rfl, rfl, ?_⟩
  norm_num [id]
