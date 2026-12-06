import OMAStatements.S_mo_374706

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  have hf_real : ∀ r : ℝ, f (r : ℂ) = (r : ℂ) := by
    have heq : (fun r : ℝ => f (r : ℂ)) = (fun r : ℝ => (r : ℂ)) := by
      refine Rat.denseRange_cast.equalizer
        (hf.comp Complex.continuous_ofReal)
        Complex.continuous_ofReal ?_
      ext q
      simp [map_ratCast]
    intro r
    exact congrFun heq r
  have hI_sq : f Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI_sq with hI | hI
  · left
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hf_real, hf_real, hI, Complex.re_add_im]
    rfl
  · right
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hf_real, hf_real, hI]
    apply Complex.ext <;> simp
