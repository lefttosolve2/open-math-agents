import OMAStatements.S_mo_286160

namespace OMA.P_mo_286160

open OMA.S_mo_286160

theorem solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  rw [abs_lt] at hh
  constructor <;> (unfold clip clipSlope; split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)


end OMA.P_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main :=
  OMA.P_mo_286160.solution
