import OMAStatements.S_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  have hsa := Real.sqrt_pos.mpr ha
  have hsc := Real.sqrt_pos.mpr hc
  have key : (b / (Real.sqrt a * Real.sqrt c))^2 ≤ 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le, div_le_one (by positivity)]
    exact hb
  exact ⟨(sq_le_one_iff_abs_le_one _).mp key, by linarith⟩
