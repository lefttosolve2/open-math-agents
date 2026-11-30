import OMAStatements.S_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x1 x2 y1 y2 h12 h1y
  have ha : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hb : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr h1y⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
