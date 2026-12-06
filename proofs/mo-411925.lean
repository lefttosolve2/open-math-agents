import OMAStatements.S_mo_411925

open MeasureTheory Set OMA.S_mo_411925

private theorem radialLogDeriv {a t : ℝ} (ht : 0 < t + a) :
    HasDerivAt (fun x : ℝ => Real.log (x + a)) (1 / (t + a)) t := by
  simpa [one_div] using ((hasDerivAt_id t).add_const a).log ht.ne'

private theorem reciprocalDeriv {a t : ℝ} (ht : 0 < t + a) :
    HasDerivAt (fun x : ℝ => (x + a)⁻¹) (-(1 / (t + a)^2)) t := by
  have h := ((hasDerivAt_id t).add_const a).inv ht.ne'
  change HasDerivAt (fun x : ℝ => (x + a)⁻¹) (-1 / (t + a)^2) t at h
  simpa only [neg_div] using h

private theorem evalIntegral (f F : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b))
    (hF : ∀ t ∈ Icc 0 b, HasDerivAt F (f t) t) :
    (∫ t in 0..b, f t) = F b - F 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [uIcc_of_le hb]
  · apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hb]

theorem OMA.solution : type_of% @OMA.S_mo_411925.main := by
  intro M hM
  let a := Real.exp (-(M + 2))
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hloga : Real.log a = -(M + 2) := Real.log_exp _
  have positive (t : ℝ) (ht : 0 ≤ t) : 0 < t + a := by linarith
  have hsource (t : ℝ) (ht : 0 ≤ t) : 0 ≤ source a t := by
    unfold source
    positivity
  have sourcePrimitive (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun t => -(2 * a) * (t + a)⁻¹) (source a t) t := by
    have heq : -(2 * a) * (-(1 / (t + a)^2)) = source a t := by
      unfold source
      ring
    simpa only [heq] using (reciprocalDeriv (positive t ht)).const_mul (-(2 * a))
  refine ⟨a, ha, ha1, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hp := positive t ht.1
    refine ⟨?_, ?_, hsource t ht.1⟩
    · have hEq : -(1 / (t + a)) / 2 = OMA.S_mo_411925.slope a t := by
        unfold OMA.S_mo_411925.slope
        field_simp [hp.ne']
      rw [← hEq]
      exact (radialLogDeriv hp).neg.div_const 2
    · have hfun : (fun s => -4 * (s * OMA.S_mo_411925.slope a s)) =ᶠ[nhds t]
          fun s => 2 + -(2 * a) * (s + a)⁻¹ := by
        have hn : ∀ᶠ s in nhds t, 0 < s + a :=
          (isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hp
        filter_upwards [hn] with s hs
        unfold OMA.S_mo_411925.slope
        field_simp
        ring
      exact ((sourcePrimitive t ht.1).const_add 2).congr_of_eventuallyEq hfun
  · let F : ℝ → ℝ := fun t =>
      (t + a) * ((Real.log (t+a))^2 - 2 * Real.log (t+a) + 2) / 4
    have hcd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4) :
        HasDerivAt F ((profile a t)^2) t := by
      have hh := radialLogDeriv (positive t ht.1)
      have hd := (((hasDerivAt_id t).add_const a).mul
        (((hh.pow 2).sub (hh.const_mul 2)).add_const 2)).div_const 4
      have hd' : HasDerivAt F
          (((Real.log (t+a))^2 - 2 * Real.log (t+a) + 2 +
            (t+a) * (2 * Real.log (t+a) * (1 / (t+a)) - 2 * (1 / (t+a)))) / 4) t := by
        simpa only [F, id_eq, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, one_mul,
          Nat.reduceSub, pow_one, Nat.cast_ofNat] using hd
      have heq : ((Real.log (t+a))^2 - 2 * Real.log (t+a) + 2 +
            (t+a) * (2 * Real.log (t+a) * (1 / (t+a)) - 2 * (1 / (t+a)))) / 4 =
          (profile a t)^2 := by
        unfold profile
        field_simp [(positive t ht.1).ne']
        ring
      rwa [heq] at hd'
    have hcont : ContinuousOn (fun t => (profile a t)^2) (Icc (0 : ℝ) 4) :=
      fun t ht => (((radialLogDeriv (positive t ht.1)).neg.div_const 2).pow 2).continuousAt.continuousWithinAt
    rw [evalIntegral _ F (by norm_num) hcont hcd]
    have hF0 : 0 ≤ F 0 := by
      have hsq := sq_nonneg (Real.log a - 1)
      simp [F]
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg ha.le (by nlinarith)
    have ht : (1 : ℝ) ≤ 4 + a := by linarith
    have hl0 : 0 ≤ Real.log (4 + a) := Real.log_nonneg ht
    have hl5 : Real.log (4 + a) ≤ 5 :=
      (Real.log_le_sub_one_of_pos (by linarith : 0 < 4 + a)).trans (by linarith)
    have hF4 : F 4 ≤ 100 := by
      unfold F
      have hsq : Real.log (4 + a)^2 ≤ 25 := by nlinarith
      have hmul : (4 + a) * (Real.log (4 + a)^2 - 2 * Real.log (4 + a) + 2) ≤ 5 * 27 :=
        mul_le_mul (by linarith) (by linarith) (by nlinarith [sq_nonneg (Real.log (4 + a) - 1)]) (by norm_num)
      linarith
    linarith
  · have hcont : ContinuousOn (source a) (Icc (0 : ℝ) 4) := by
      unfold source
      exact continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
        (fun t ht => pow_ne_zero _ (positive t ht.1).ne')
    have habs : (∫ t in (0 : ℝ)..4, |source a t|) = ∫ t in (0 : ℝ)..4, source a t :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
        exact abs_of_nonneg (hsource t ht.1))
    rw [habs]
    rw [evalIntegral _ _ (by norm_num) hcont (fun t ht => sourcePrimitive t ht.1)]
    simp only [zero_add]
    have hpos : 0 ≤ (2 * a) * (4 + a)⁻¹ := by positivity
    have heq : -(2 * a) * a⁻¹ = -2 := by field_simp [ha.ne']
    rw [heq]
    linarith
  · let F : ℝ → ℝ := fun t => Real.log (t + a) + a * (t + a)⁻¹
    have hcd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt F (4 * t * (OMA.S_mo_411925.slope a t)^2) t := by
      have hh := positive t ht.1
      have heq : 1 / (t+a) + a * (-(1 / (t+a)^2)) = 4 * t * (OMA.S_mo_411925.slope a t)^2 := by
        unfold OMA.S_mo_411925.slope
        field_simp [hh.ne']
        ring
      rw [← heq]
      exact (radialLogDeriv hh).add ((reciprocalDeriv hh).const_mul a)
    have hcont : ContinuousOn (fun t => 4 * t * (OMA.S_mo_411925.slope a t)^2) (Icc (0 : ℝ) 1) := by
      unfold OMA.S_mo_411925.slope
      apply (continuous_const.mul continuous_id).continuousOn.mul
      apply ContinuousOn.pow
      exact continuousOn_const.div ((continuous_const.mul
        (continuous_id.add continuous_const)).continuousOn)
        (fun t ht => mul_ne_zero (by norm_num) (positive t ht.1).ne')
    rw [evalIntegral _ F (by norm_num) hcont hcd]
    have hF0 : F 0 = -(M + 2) + 1 := by
      simp [F, hloga, ha.ne']
    have hF1 : 0 ≤ F 1 := by
      unfold F
      have hlog := Real.log_nonneg (show 1 ≤ 1 + a by linarith)
      have hinv : 0 ≤ a * (1 + a)⁻¹ := by positivity
      exact add_nonneg hlog hinv
    linarith
