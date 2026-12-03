import OMAStatements.S_mo_219613

namespace OMA.P_mo_219613

theorem solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hidx
  haveI : H.Normal := Subgroup.normal_of_index_eq_two hidx
  rcases ‹IsSimpleGroup G›.eq_bot_or_eq_top_of_normal H ‹H.Normal› with rfl | rfl
  · rw [Subgroup.index_bot] at hidx
    exact hcard hidx
  · rw [Subgroup.index_top] at hidx
    omega

end OMA.P_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main :=
  OMA.P_mo_219613.solution
