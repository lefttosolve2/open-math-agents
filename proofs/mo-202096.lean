import OMAStatements.S_mo_202096

open OMA.S_mo_202096

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  constructor
  · decide +kernel
  constructor
  · intro s i j hij
    simp only [matrix, if_neg hij]
    split_ifs <;> norm_num
  constructor
  · decide +kernel
  · decide +kernel