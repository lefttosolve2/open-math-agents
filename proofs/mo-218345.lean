import OMAStatements.S_mo_218345

open OMA.S_mo_218345

theorem OMA.solution : type_of% @OMA.S_mo_218345.main := by
  refine ⟨fun _ => Set.Icc (-1) 1, Real.sin, fun _ => rfl, ?_, ?_⟩
  · intro t
    have hd : deriv Real.sin t = Real.cos t := Real.deriv_sin ▸ rfl
    refine ⟨?_, ?_⟩
    · rw [hd]; exact Real.hasDerivAt_sin t
    · rw [hd]; exact ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  · rintro ⟨F, hF⟩
    have h0 := hF 0
    have h1 := hF Real.pi
    simp only [Real.sin_zero, Real.sin_pi, Real.deriv_sin, Real.cos_zero, Real.cos_pi] at h0 h1
    rw [h0] at h1
    norm_num at h1
