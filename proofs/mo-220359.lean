import OMAStatements.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl; simp at h
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    have : (v / u).im = (u.re * v.im - u.im * v.re) / Complex.normSq u := by
      rw [Complex.div_im]; field_simp
    rw [this]
    exact div_pos h hn
  · refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    have : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
      simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring
    rw [this]; exact mul_pos hn hτ
