import OMAStatements.S_mo_219613

-- Problem: mo-219613
-- Upstream: formal-conjectures statements/mo-219613.lean (declaration OMA.S_mo_219613.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. An index-2 subgroup is normal, so it is bot or top in a simple group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hG H hH
  have hn : H.Normal := Subgroup.normal_of_index_eq_two hH
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hn with rfl | rfl
  · rw [Subgroup.index_bot] at hH
    exact hG hH
  · rw [Subgroup.index_top] at hH
    norm_num at hH
