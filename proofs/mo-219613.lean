import OMAStatements.S_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hidx
  have hnormal : H.Normal := Subgroup.normal_of_index_eq_two hidx
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hnormal with h | h
  · subst H
    apply hcard
    simpa only [Subgroup.index_bot] using hidx
  · subst H
    simp at hidx