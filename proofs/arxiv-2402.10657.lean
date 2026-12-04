import OMAStatements.S_arxiv_2402_10657

open OMA.S_arxiv_2402_10657 MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hM M σM
  change 0 < M at hM
  have hσM : 0 < σM := by dsimp [σM,criticalDensity]; positivity
  have bounds (σ r : ℝ) (hc : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (hr : 0 < r) :
      0 ≤ enclosedMass ρ r ∧ enclosedMass ρ r ≤ M ∧
      enclosedMass ρ r ≤ 4*π*(r^3/3)*σ := by
    have sub : Ioc 0 r ⊆ Ioi (0:ℝ) := fun _ h => h.1
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => t^2*ρ t) :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => mul_nonneg (sq_nonneg _) (hρ t ht.le))
    refine ⟨?_,?_,?_⟩
    · unfold enclosedMass
      apply mul_nonneg (by positivity)
      exact intervalIntegral.integral_nonneg hr.le fun t ht => mul_nonneg (sq_nonneg _) (hρ t ht.1)
    · unfold enclosedMass
      dsimp [M,totalMass]
      rw [intervalIntegral.integral_of_le hr.le]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hInt hn sub.eventuallyLE) (by positivity)
    · have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr (hInt.mono_set sub)
      have h2 : IntervalIntegrable (fun t : ℝ => t^2*σ) volume 0 r := by
        apply Continuous.intervalIntegrable; fun_prop
      have h := intervalIntegral.integral_mono_on hr.le h1 h2 (fun t ht =>
        mul_le_mul_of_nonneg_left (hc t ht.1) (sq_nonneg _))
      rw [intervalIntegral.integral_mul_const, integral_pow] at h
      unfold enclosedMass
      norm_num at h
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*π)]
  have bound (σ : ℝ) (hc : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
      2*enclosedMass ρ r/r ≤ (σ/σM)^((1:ℝ)/3) := by
    obtain ⟨hn,hle,hc'⟩ := bounds σ r hc hr
    have hσ := (hρ 0 le_rfl).trans (hc 0 le_rfl)
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (div_nonneg hσ hσM.le) (by norm_num),
      show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
    have cube := mul_le_mul (sq_le_sq' (by linarith) hle) hc' hn (sq_nonneg M)
    change (2*enclosedMass ρ r/r)^3 ≤ σ / (3/(32*π*M^2))
    rw [div_div_eq_mul_div]
    field_simp [hr.ne',hM.ne']
    nlinarith only [cube]
  refine ⟨fun σ hc _ r hr => bound σ hc r hr, ?_, ?_⟩
  · intro σ hc hlt r hr
    exact ⟨bound σ hc r hr, rpow_lt_one (div_nonneg ((hρ 0 le_rfl).trans (hc 0 le_rfl)) hσM.le)
      ((div_lt_one hσM).mpr hlt) (by norm_num)⟩
  · intro hc r hr heq
    obtain ⟨hn,hle,hc'⟩ := bounds σM r hc hr
    have he := (div_eq_one_iff_eq hr.ne').mp heq
    have hrle : r ≤ 2*M := by linarith
    change enclosedMass ρ r ≤ 4*π*(r^3/3)*(3/(32*π*M^2)) at hc'
    field_simp at hc'
    have hh : 4*M^2 ≤ r^2 := by
      by_contra! h
      nlinarith only [mul_lt_mul_of_pos_right h hr,he,
        congrArg (fun t : ℝ => t * (16*M^2)) he,hc']
    nlinarith [sq_nonneg (2*M-r),mul_nonneg (sub_nonneg.mpr hrle) hr.le]
