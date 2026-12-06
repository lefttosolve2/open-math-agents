import OMAStatements.S_mo_212259

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp
    ring
  · simp
