import OMAStatements.S_mo_138630

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu_one
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hsub_ne : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu_one)
  constructor <;> field_simp [hu_ne, hsub_ne] <;> ring
