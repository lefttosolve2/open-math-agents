import OMAStatements.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hsq : Real.sqrt (1 - d ^ 2 / 4) ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d / 2 := by nlinarith
    have hy2 : y ^ 2 = Real.sqrt (1 - d ^ 2 / 4) ^ 2 := by nlinarith
    exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp hy2⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
