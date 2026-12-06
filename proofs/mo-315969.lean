import OMAStatements.S_mo_315969

theorem OMA.solution : type_of% @OMA.S_mo_315969.main := by
  unfold OMA.S_mo_315969.f
  constructor <;> norm_num
