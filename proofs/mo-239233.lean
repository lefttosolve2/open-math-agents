import OMAStatements.S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  constructor
  · intro r hr
    constructor <;> nlinarith
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel