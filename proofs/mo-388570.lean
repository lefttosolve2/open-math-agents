import OMAStatements.S_mo_388570

namespace OMA.P_mo_388570

theorem solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb hsum
  rw [max_le_iff]
  constructor <;> linarith [le_max_left c d, le_max_right c d]

end OMA.P_mo_388570

theorem OMA.solution : type_of% @OMA.S_mo_388570.main :=
  OMA.P_mo_388570.solution
