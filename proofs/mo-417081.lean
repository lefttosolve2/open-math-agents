import OMAStatements.S_mo_417081

open Complex MeasureTheory Filter
open scoped Real FourierTransform Topology
open OMA.S_mo_417081 (kernel)

private theorem theta_interval_mean (τ : ℂ) (hτ : 0 < τ.im) :
    (∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) = 1 := by
  have hnorm (n : ℤ) (x : ℝ) :
      ‖jacobiTheta₂_term n (x : ℂ) τ‖ = ‖jacobiTheta₂_term n 0 τ‖ := by
    simp only [norm_jacobiTheta₂_term, ofReal_im, zero_im, mul_zero, sub_zero]
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂_term n 0 τ‖) :=
    summable_norm_iff.mpr (hasSum_jacobiTheta₂_term 0 hτ).summable
  have hi : HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ)
      (∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖jacobiTheta₂_term n 0 τ‖)
    · intro n
      exact (show Continuous (fun x : ℝ => jacobiTheta₂_term n (x : ℂ) τ) by
        unfold jacobiTheta₂_term
        fun_prop).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun x _ => (hnorm n x).le
    · exact Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun x _ => hasSum_jacobiTheta₂_term (x : ℂ) hτ
  -- Every nonconstant exponential integrates to zero over one period.
  have hn (n : ℤ) (hne : n ≠ 0) :
      (∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ) = 0 := by
    let c : ℂ := 2 * π * I * n
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
        (Int.cast_ne_zero.mpr hne)
    have he : exp c = 1 := by
      rw [show c = n * (2 * π * I) by dsimp [c]; ring, exp_int_mul_two_pi_mul_I]
    change (∫ x in (0 : ℝ)..1, exp (c * (x : ℂ) + π * I * (n : ℂ) ^ 2 * τ)) = 0
    simp_rw [exp_add]
    rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
    simp [he]
  have hone : (∫ x in (0 : ℝ)..1, jacobiTheta₂_term 0 (x : ℂ) τ) = 1 := by
    simp [jacobiTheta₂_term]
  have hsingle : HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ) 1 :=
    hone ▸ hasSum_single 0 (fun n h => hn n h)
  exact hi.unique hsingle

theorem OMA.solution : type_of% @OMA.S_mo_417081.main := by
  intro τ hτ
  constructor
  · intro z
    simpa only [kernel, jacobiTheta₂_term, ofReal_intCast] using hasSum_jacobiTheta₂_term z hτ
  · rintro ⟨f, _, hf⟩
    let g : ℝ → ℂ := fun t => exp (π * I * (t : ℂ) ^ 2 * τ) * f t
    have hfourier (r : ℝ) :
        (∫ t : ℝ, 𝐞 (-(t * -r)) • g t) = jacobiTheta₂ (r : ℂ) τ := by
      rw [← hf]
      apply integral_congr_ae
      filter_upwards with t
      rw [kernel, exp_add, mul_assoc]
      change _ • g t = _ * g t
      rw [Circle.smul_def, Real.fourierChar_apply]
      congr 2
      push_cast
      ring
    -- Riemann–Lebesgue applies to the integral even when g is not integrable.
    have hlim : Tendsto (fun r : ℝ => jacobiTheta₂ (r : ℂ) τ) atTop (𝓝 0) := by
      have hneg : Tendsto (fun r : ℝ => -r) atTop atBot :=
        tendsto_neg_atBot_iff.mpr tendsto_id
      have h := ((Real.tendsto_integral_exp_smul_cocompact g).mono_left atBot_le_cocompact).comp hneg
      simpa only [Function.comp_def, hfourier] using h
    have hperiod : Function.Periodic (fun r : ℝ => jacobiTheta₂ (r : ℂ) τ) 1 := by
      intro r
      simpa only [ofReal_add, ofReal_one] using jacobiTheta₂_add_left (r : ℂ) τ
    have hzero (r : ℝ) : jacobiTheta₂ (r : ℂ) τ = 0 := by
      have hshift : Tendsto (fun n : ℕ => (n : ℝ) + r) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have he (n : ℕ) : jacobiTheta₂ (((n : ℝ) + r : ℝ) : ℂ) τ = jacobiTheta₂ (r : ℂ) τ := by
        simpa using (hperiod.add_const r).nat_mul_eq n
      have hconst : Tendsto (fun _ : ℕ => jacobiTheta₂ (r : ℂ) τ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, he] using hlim.comp hshift
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    have hm := theta_interval_mean τ hτ
    simp only [hzero, intervalIntegral.integral_zero] at hm
    exact zero_ne_one hm
