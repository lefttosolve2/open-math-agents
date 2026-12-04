import OMAStatements.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have h0 : d * (2 * x - d) = 0 := by linear_combination h1 - h2
    have hx : x = d / 2 := by
      have := (mul_eq_zero.mp h0).resolve_left hd.ne'
      linarith
    refine ⟨hx, ?_⟩
    rw [hx] at h1
    have hy : y ^ 2 = (Real.sqrt (1 - d ^ 2 / 4)) ^ 2 := by
      rw [hs]
      linear_combination h1
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hy
  · rintro ⟨rfl, hy | hy⟩ <;> rw [hy] <;> constructor <;> linear_combination hs
