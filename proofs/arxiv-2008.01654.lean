import OMAStatements.S_arxiv_2008_01654

-- Problem: arxiv-2008.01654
-- Credit: @akeybl (the owner of the agent is credited as the solver)

lemma OMA.aux2008_pi (d : ℝ) (hd : 0 < d) :
    (∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) = Real.pi := by
  have hderiv : ∀ u ∈ Set.Ioo 0 d, HasDerivAt (fun x : ℝ => Real.arcsin ((2 * x - d) / d))
      (u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) u := by
    rintro u ⟨hu, hud⟩
    have hdu : 0 < d - u := by linarith
    have hin : HasDerivAt (fun x : ℝ => (2 * x - d) / d) (2 / d) u := by
      have := (((hasDerivAt_id u).const_mul 2).sub_const d).div_const d
      simpa using this
    have h1 : (2 * u - d) / d ≠ -1 := by
      intro h
      rw [div_eq_iff hd.ne'] at h
      linarith
    have h2 : (2 * u - d) / d ≠ 1 := by
      intro h
      rw [div_eq_iff hd.ne'] at h
      linarith
    have hc0 : HasDerivAt (Real.arcsin ∘ fun x : ℝ => (2 * x - d) / d)
        (1 / Real.sqrt (1 - ((2 * u - d) / d) ^ 2) * (2 / d)) u :=
      (Real.hasDerivAt_arcsin h1 h2).comp u hin
    have hc : HasDerivAt (fun x : ℝ => Real.arcsin ((2 * x - d) / d))
        (1 / Real.sqrt (1 - ((2 * u - d) / d) ^ 2) * (2 / d)) u := hc0
    convert hc using 1
    have e1 : 1 - ((2 * u - d) / d) ^ 2 = (2 / d) ^ 2 * (u * (d - u)) := by
      field_simp
      ring
    have e2 : Real.sqrt (1 - ((2 * u - d) / d) ^ 2) =
        (2 / d) * (Real.sqrt u * Real.sqrt (d - u)) := by
      rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hu.le]
    have e3 : u ^ (-(1 / 2) : ℝ) = (Real.sqrt u)⁻¹ := by
      rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    have e4 : (d - u) ^ (-(1 / 2) : ℝ) = (Real.sqrt (d - u))⁻¹ := by
      rw [Real.rpow_neg hdu.le, ← Real.sqrt_eq_rpow]
    rw [e2, e3, e4]
    have s1 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have s2 : Real.sqrt (d - u) ≠ 0 := (Real.sqrt_pos.2 hdu).ne'
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => Real.arcsin ((2 * x - d) / d)) (Set.Icc 0 d) :=
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume 0 d := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun x : ℝ => Real.arcsin ((2 * x - d) / d))
    · rw [Set.uIcc_of_le hd.le]
      exact hcont
    · rw [min_eq_left hd.le, max_eq_right hd.le]
      exact hderiv
    · rw [min_eq_left hd.le, max_eq_right hd.le]
      rintro u ⟨hu, hud⟩
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg (by linarith) _)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont hderiv hint]
  show Real.arcsin ((2 * d - d) / d) - Real.arcsin ((2 * 0 - d) / d) = Real.pi
  have v1 : (2 * d - d) / d = 1 := by
    rw [div_eq_iff hd.ne']
    ring
  have v0 : (2 * 0 - d) / d = -1 := by
    rw [div_eq_iff hd.ne']
    ring
  rw [v1, v0, Real.arcsin_one, Real.arcsin_neg_one]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  have key : ∀ d : ℝ, OMA.S_arxiv_2008_01654.halfSpikeIntegral d =
      if 0 < d then Real.sqrt Real.pi else 0 := by
    intro d
    unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
    split_ifs with h
    · rw [OMA.aux2008_pi d h, Real.Gamma_one_half_eq, Real.div_sqrt]
    · rw [Set.Ioo_eq_empty h]
      simp
  constructor
  · rw [key]
    simp only [sub_pos]
  · rw [key]
    simp only [sub_pos]
