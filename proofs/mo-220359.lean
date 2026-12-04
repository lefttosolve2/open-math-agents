import OMAStatements.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v h
    have hu : u ≠ 0 := by
      intro heq
      subst u
      simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, ?_⟩
    · rw [Complex.div_im]
      rw [← sub_div]
      apply div_pos
      · nlinarith [h]
      · exact hn
    · exact mul_div_cancel₀ v hu
  · intro u τ hu ht
    constructor
    · have h : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
        simp [Complex.mul_re, Complex.mul_im, Complex.normSq]
        ring
      rw [h]
      exact mul_pos (Complex.normSq_pos.mpr hu) ht
    · exact mul_div_cancel_left₀ τ hu