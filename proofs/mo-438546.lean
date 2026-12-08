import OMAStatements.S_mo_438546

open OMA.S_mo_438546

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  simp only [List.map_append, List.prod_append] at *
  simp [ha, hb]
