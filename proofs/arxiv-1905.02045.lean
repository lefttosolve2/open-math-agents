import OMAStatements.S_arxiv_1905_02045

open MeasureTheory Complex Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω_ne : ω ≠ 0 := hω 0 (by norm_num)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h_slit : ∀ t : ℝ, 0 ≤ t → 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) ∈ slitPlane := by
    intro t ht
    rw [mem_slitPlane_iff]
    by_contra h
    push Not at h
    rcases h with ⟨hre, him⟩
    set z : ℂ := 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    have h1 : ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) = ((1 - z.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hz_eq]
      simp [z]
    have h1_pos : (0 : ℝ) < 1 - z.re := by linarith
    have hω_eq : ω = ((Real.exp (-2 * Real.pi * t) / (1 - z.re) : ℝ) : ℂ) := by
      have h_inv : ω⁻¹ = ((1 - z.re : ℝ) : ℂ) / (Real.exp (-2 * Real.pi * t) : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne')]
        exact h1
      have h_inv2 := congr_arg Inv.inv h_inv
      simp only [inv_inv, inv_div] at h_inv2
      rw [Complex.ofReal_div]
      exact h_inv2
    have h_le : Real.exp (-2 * Real.pi * t) / (1 - z.re) ≤ 1 := by
      rw [div_le_one h1_pos]
      have hexp_le : Real.exp (-2 * Real.pi * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    exact hω _ h_le hω_eq
  have h_denom_ne : ∀ t : ℝ, 0 ≤ t → ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
    intro t ht h0
    apply slitPlane_ne_zero (h_slit t ht)
    have h_eq : ω * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := sub_eq_zero.mp h0
    have h_exp_neg : (Real.exp (-2 * Real.pi * t) : ℂ) = (Real.exp (2 * Real.pi * t) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Real.exp_neg]
      ring_nf
    rw [h_exp_neg]
    calc 1 - ω⁻¹ * (Real.exp (2 * Real.pi * t) : ℂ)⁻¹
        = 1 - (ω * (Real.exp (2 * Real.pi * t) : ℂ))⁻¹ := by rw [mul_inv_rev, mul_comm]
    _ = 1 - 1⁻¹ := by rw [h_eq]
    _ = 0 := by norm_num
  let f : ℝ → ℂ := fun t => (1 / (2 * (Real.pi : ℂ))) * Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))
  let f' : ℝ → ℂ := fun t => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h_lin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * Real.pi)
    have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-2 * Real.pi * s)) (Real.exp (-2 * Real.pi * t) * (-2 * Real.pi)) t :=
      h_lin.exp
    have h_cexp : HasDerivAt (fun s : ℝ => (Real.exp (-2 * Real.pi * s) : ℂ)) ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ) t :=
      h_exp.ofReal_comp
    have h_arg : HasDerivAt (fun s : ℝ => 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * s) : ℂ))
        (-(ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ))) t :=
      ((h_cexp.const_mul ω⁻¹).const_sub (1 : ℂ)).congr_deriv (by ring)
    have h_log : HasDerivAt (fun s : ℝ => Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * s) : ℂ)))
        ((1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))⁻¹ *
          (-(ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)))) t := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_log (h_slit t ht0)).comp t h_arg
    have h_mul := h_log.const_mul (1 / (2 * (Real.pi : ℂ)))
    refine h_mul.congr_deriv ?_
    have h_slit_ne : 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 :=
      slitPlane_ne_zero (h_slit t ht0)
    have hexp_ne : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos (2 * Real.pi * t)).ne'
    have hdn := h_denom_ne t ht0
    have h_exp_neg : (Real.exp (-2 * Real.pi * t) : ℂ) = (Real.exp (2 * Real.pi * t) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Real.exp_neg]
      ring_nf
    dsimp [f']
    rw [h_exp_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    field_simp [hω_ne, hpi_ne, h_slit_ne, hdn, hexp_ne]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hf_tendsto : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -2 * Real.pi * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 : Tendsto (fun t : ℝ => (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp h2
    have h4 : Tendsto (fun t : ℝ => 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (nhds 1) := by
      have h4' := (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := ω⁻¹)).mul h3)
      simpa only [mul_zero, sub_zero] using h4'
    have h_log_cont : ContinuousAt Complex.log 1 :=
      (Complex.hasDerivAt_log one_mem_slitPlane).continuousAt
    have h5 : Tendsto (fun t : ℝ => Complex.log (1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))) atTop (nhds 0) := by
      have h5' := h_log_cont.tendsto.comp h4
      simpa only [Function.comp_def, Complex.log_one] using h5'
    have h6 := (tendsto_const_nhds (x := 1 / (2 * (Real.pi : ℂ)))).mul h5
    simpa only [mul_zero] using h6
  have hf'_int : IntegrableOn f' (Set.Ioi 0) volume := by
    set T : ℝ := max 0 (Real.log (2 / ‖ω‖) / (2 * Real.pi))
    have hT0 : 0 ≤ T := le_max_left _ _
    have hT_exp : 2 / ‖ω‖ ≤ Real.exp (2 * Real.pi * T) := by
      have h1 : Real.log (2 / ‖ω‖) / (2 * Real.pi) ≤ T := le_max_right _ _
      have h2 : Real.log (2 / ‖ω‖) ≤ 2 * Real.pi * T := by linarith [(div_le_iff₀ hpi_pos).mp h1]
      have h_pos : 0 < 2 / ‖ω‖ := div_pos two_pos (norm_pos_iff.mpr hω_ne)
      rw [← Real.exp_le_exp, Real.exp_log h_pos] at h2
      exact h2
    have h_cont : ContinuousOn f' (Set.Icc 0 T) := by
      refine ContinuousOn.div continuousOn_const ?_ (fun t ht => h_denom_ne t ht.1)
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub continuous_const).continuousOn
    have h_int1 : IntegrableOn f' (Set.Ioc 0 T) volume :=
      h_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_exp_int : IntegrableOn (fun t : ℝ => (2 / ‖ω‖) * Real.exp (-(2 * Real.pi) * t)) (Set.Ioi T) volume := by
      exact (integrableOn_exp_mul_Ioi (by linarith [hpi_pos]) T).const_mul (2 / ‖ω‖)
    have h_int2 : IntegrableOn f' (Set.Ioi T) volume := by
      refine h_exp_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.div continuousOn_const ?_ (fun t ht => h_denom_ne t (hT0.trans ht.le))
        exact ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub continuous_const).continuousOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_ge : T ≤ t := ht.le
        have hexp_ge : 2 / ‖ω‖ ≤ Real.exp (2 * Real.pi * t) :=
          hT_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_ge hpi_pos.le))
        have h_one_le : 1 ≤ (‖ω‖ / 2) * Real.exp (2 * Real.pi * t) := by
          have hω_norm : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
          calc 1 = (‖ω‖ / 2) * (2 / ‖ω‖) := by field_simp [hω_norm.ne']
          _ ≤ (‖ω‖ / 2) * Real.exp (2 * Real.pi * t) := mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        have h_denom_lb : (‖ω‖ / 2) * Real.exp (2 * Real.pi * t) ≤ ‖ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1‖ := by
          have h_tri : ‖ω * (Real.exp (2 * Real.pi * t) : ℂ)‖ - ‖(1 : ℂ)‖ ≤ ‖ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1‖ :=
            norm_sub_norm_le _ _
          have h_norm_prod : ‖ω * (Real.exp (2 * Real.pi * t) : ℂ)‖ = ‖ω‖ * Real.exp (2 * Real.pi * t) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [h_norm_prod, norm_one] at h_tri
          linarith
        have h_lb_pos : 0 < (‖ω‖ / 2) * Real.exp (2 * Real.pi * t) := by positivity
        calc ‖f' t‖ = 1 / ‖ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1‖ := by simp [f']
        _ ≤ 1 / ((‖ω‖ / 2) * Real.exp (2 * Real.pi * t)) := one_div_le_one_div_of_le h_lb_pos h_denom_lb
        _ = (2 / ‖ω‖) * Real.exp (-(2 * Real.pi) * t) := by
          rw [neg_mul, Real.exp_neg]
          field_simp [hω_ne]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT0]
    exact h_int1.union h_int2
  have h_res := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hf_tendsto
  convert h_res using 1
  simp [f]
  ring
