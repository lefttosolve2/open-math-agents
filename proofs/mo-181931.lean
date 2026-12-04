import OMAStatements.S_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P instK instP rank det degree line hr hd v target hdeg
  let w := v + line target - line (det v)
  have hdet : det w = target := by
    simp only [w, map_sub, map_add, hd]
    abel
  refine ⟨w, ?_, hdet, ?_⟩
  · simp only [w, map_sub, map_add, hr, add_sub_cancel_right]
  · rw [hdet]
    exact hdeg
