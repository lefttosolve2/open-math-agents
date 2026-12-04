import OMAStatements.S_mo_228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G H _ _ a f ha
  constructor <;> intro h g k
  all_goals have hh := h g k
  all_goals have hs := ha g k
  all_goals cases hg : a g <;> cases hk : a k <;> simp_all [mul_comm]
  all_goals have hi := congrArg Inv.inv hh
  all_goals simpa [mul_comm] using hi