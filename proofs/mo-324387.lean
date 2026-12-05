import OMAStatements.S_mo_324387
open OMA.S_mo_324387

theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [W, E, Xcoord, Ycoord, Ucoord, Vcoord]
  all_goals decide +kernel