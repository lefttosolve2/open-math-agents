import OMAStatements.S_mo_181767

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide, fun v => by revert v; decide, fun v w => by revert v w; decide,
    fun v w => by revert v w; decide⟩
