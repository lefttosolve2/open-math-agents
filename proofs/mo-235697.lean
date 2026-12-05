import OMAStatements.S_mo_235697

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · intro c r h₁ h₂
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    linarith
  · norm_num