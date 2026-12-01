import OMAStatements.S_mo_510869

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-1600 / 243, 484 / 243, -1587 / 243, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · refine ⟨20240 / 2187, ?_⟩
    norm_num
  · norm_num [Rat.isSquare_iff]
  · norm_num [Rat.isSquare_iff]
  · norm_num [Rat.isSquare_iff]
