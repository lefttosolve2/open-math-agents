import OMAStatements.S_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ hSimp hcard H hidx
  have hNorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  rcases hSimp.eq_bot_or_eq_top_of_normal H hNorm with rfl | rfl
  · rw [Subgroup.index_bot] at hidx
    exact hcard hidx
  · rw [Subgroup.index_top] at hidx
    norm_num at hidx
