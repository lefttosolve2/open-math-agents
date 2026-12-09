import OMAStatements.S_mo_383246

open OMA.S_mo_383246 MeasureTheory

lemma hemi_hasDeriv_x (R x y : ℝ) (h : x ^ 2 + y ^ 2 < R ^ 2) :
    HasDerivAt (fun s => hemi R s y) (-x / Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) x := by
  have hpos : 0 < R ^ 2 - x ^ 2 - y ^ 2 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => R ^ 2 - s ^ 2 - y ^ 2) (-(2 * x)) x := by
    have := (((hasDerivAt_pow 2 x).const_sub (R ^ 2)).sub_const (y ^ 2))
    simpa using this
  have h3 := h1.sqrt hpos.ne'
  unfold hemi
  convert h3 using 1
  have : Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

lemma hemi_hasDeriv_y (R x y : ℝ) (h : x ^ 2 + y ^ 2 < R ^ 2) :
    HasDerivAt (fun s => hemi R x s) (-y / Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) y := by
  have hpos : 0 < R ^ 2 - x ^ 2 - y ^ 2 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => R ^ 2 - x ^ 2 - s ^ 2) (-(2 * y)) y := by
    have := ((hasDerivAt_pow 2 y).const_sub (R ^ 2 - x ^ 2))
    simpa using this
  have h3 := h1.sqrt hpos.ne'
  unfold hemi
  convert h3 using 1
  have : Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

lemma dens_eq (R x y : ℝ) (hR : 0 < R) (h : x ^ 2 + y ^ 2 < R ^ 2) :
    areaDensity R x y = R / (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) ^ 3 := by
  have hpos : 0 < R ^ 2 - x ^ 2 - y ^ 2 := by linarith
  set s := Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hss : s ^ 2 = R ^ 2 - x ^ 2 - y ^ 2 := Real.sq_sqrt hpos.le
  unfold areaDensity
  rw [(hemi_hasDeriv_x R x y h).deriv, (hemi_hasDeriv_y R x y h).deriv]
  have hh : hemi R x y = s := rfl
  rw [hh]
  have : 1 + (-x / s) ^ 2 + (-y / s) ^ 2 = (R / s) ^ 2 := by
    field_simp
    nlinarith [hss]
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

lemma antideriv (R r : ℝ) (h : r ^ 2 < R ^ 2) :
    HasDerivAt (fun r => R / Real.sqrt (R ^ 2 - r ^ 2))
      (r * (R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3)) r := by
  have hpos : 0 < R ^ 2 - r ^ 2 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => R ^ 2 - s ^ 2) (-(2 * r)) r := by
    have := ((hasDerivAt_pow 2 r).const_sub (R ^ 2))
    simpa using this
  have h3 := (hasDerivAt_const r R).div (h1.sqrt hpos.ne') (Real.sqrt_pos.2 hpos).ne'
  have hs0 : 0 < Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_pos.2 hpos
  have hss : (Real.sqrt (R ^ 2 - r ^ 2)) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
  have h4 : HasDerivAt (fun r => R / Real.sqrt (R ^ 2 - r ^ 2))
      ((0 * Real.sqrt (R ^ 2 - r ^ 2) - R * (-(2 * r) / (2 * Real.sqrt (R ^ 2 - r ^ 2))))
        / Real.sqrt (R ^ 2 - r ^ 2) ^ 2) r := h3
  refine h4.congr_deriv ?_
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_383246.main := by
  intro R ε hR hε hεR
  have hc : 0 < R ^ 2 - ε ^ 2 := by nlinarith
  set c := R ^ 2 - ε ^ 2 with hcdef
  set ρ := Real.sqrt c with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hc
  have hρ2 : ρ ^ 2 = c := Real.sq_sqrt hc.le
  set G : ℝ → ℝ := fun r => if r ^ 2 < c then R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3 else 0 with hG
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← integral_indicator hmeas]
  rw [← integral_comp_polarCoord_symm]
  have hfun : ∀ p : ℝ × ℝ, p.1 • ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < c}.indicator
      (fun p => areaDensity R p.1 p.2) (polarCoord.symm p)) = (p.1 * G p.1) * 1 := by
    intro p
    simp only [polarCoord_symm_apply, Set.indicator, Set.mem_ofPred_eq, hG, smul_eq_mul, mul_one]
    have hsc : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq p.2
      nlinarith
    rw [hsc]
    split_ifs with h1
    · rw [dens_eq R _ _ hR (by rw [hsc]; nlinarith)]
      have : R ^ 2 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2 = R ^ 2 - p.1 ^ 2 := by
        rw [sub_sub, ← hsc]
      rw [this]
    · simp
  simp_rw [hfun]
  have hpm := setIntegral_prod_mul (μ := volume) (ν := volume) (fun r : ℝ => r * G r)
    (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi)
  rw [polarCoord_target, Measure.volume_eq_prod, hpm]
  simp only [integral_const, smul_eq_mul, mul_one]
  have hmt : MeasurableSet {r : ℝ | r ^ 2 < c} := measurableSet_lt (by fun_prop) measurable_const
  have h1 : ∫ r in Set.Ioi (0 : ℝ), r * G r
      = ∫ r in Set.Ioo 0 ρ, r * (R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3) := by
    have : ∀ r : ℝ, r * G r = {r : ℝ | r ^ 2 < c}.indicator
        (fun r => r * (R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3)) r := by
      intro r
      simp only [hG, Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> simp
    simp_rw [this]
    rw [setIntegral_indicator hmt]
    have hset : Set.Ioi (0 : ℝ) ∩ {r : ℝ | r ^ 2 < c} = Set.Ioo 0 ρ := by
      ext r
      show (0 < r ∧ r ^ 2 < c) ↔ (0 < r ∧ r < ρ)
      constructor
      · rintro ⟨h0, h2⟩
        refine ⟨h0, ?_⟩
        by_contra hh
        push Not at hh
        nlinarith
      · rintro ⟨h0, h2⟩
        refine ⟨h0, ?_⟩
        nlinarith
    rw [hset]
  have hfc : ∀ r ∈ Set.uIcc 0 ρ, HasDerivAt (fun r => R / Real.sqrt (R ^ 2 - r ^ 2))
      (r * (R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3)) r := by
    intro r hr
    rw [Set.uIcc_of_le hρ0.le] at hr
    apply antideriv R r
    nlinarith [hr.1, hr.2]
  have hcont : ContinuousOn (fun r : ℝ => r * (R / (Real.sqrt (R ^ 2 - r ^ 2)) ^ 3))
      (Set.uIcc 0 ρ) := by
    apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.pow
      exact Real.continuous_sqrt.comp_continuousOn (by fun_prop)
    · intro r hr
      rw [Set.uIcc_of_le hρ0.le] at hr
      have : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact (pow_pos (Real.sqrt_pos.2 this) 3).ne'
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ0.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hfc (hcont.intervalIntegrable)]
  have e1 : R ^ 2 - ρ ^ 2 = ε ^ 2 := by rw [hρ2, hcdef]; ring
  have e2 : Real.sqrt (R ^ 2 - ρ ^ 2) = ε := by rw [e1]; exact Real.sqrt_sq hε.le
  have e3 : Real.sqrt (R ^ 2 - 0 ^ 2) = R := by
    rw [show R ^ 2 - 0 ^ 2 = R ^ 2 by ring]; exact Real.sqrt_sq hR.le
  simp only [e2, e3]
  have : (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).real Set.univ = 2 * Real.pi := by
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  rw [this]
  field_simp
  ring
