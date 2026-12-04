import OMAStatements.S_mo_251895

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, fun h => by simpa using congrFun h 0, fun x => ⟨by simp, by simp⟩,
    fun v => ⟨by simp, by simp⟩⟩
