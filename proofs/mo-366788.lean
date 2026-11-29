import OMAStatements.S_mo_366788

open OMA.S_mo_366788

theorem OMA.solution : type_of% @OMA.S_mo_366788.main := by
  intro i j k x hx
  simp only [blockSwap]
  split_ifs <;> omega