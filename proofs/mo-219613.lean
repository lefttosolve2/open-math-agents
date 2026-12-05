import OMAStatements.S_mo_219613

namespace OMA.P_mo_219613

/-- A simple group `G` with `Nat.card G ≠ 2` has no subgroup of index `2`: any index-`2`
subgroup `H` is normal, so simplicity forces `H = ⊤` (index `1`) or `H = ⊥` (making `Nat.card G = 2`). -/
theorem solution_main : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hidx
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  rcases hnorm.eq_bot_or_eq_top with rfl | rfl
  · rw [Subgroup.index_bot] at hidx
    exact hcard hidx
  · simp at hidx

end OMA.P_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main :=
  OMA.P_mo_219613.solution_main
