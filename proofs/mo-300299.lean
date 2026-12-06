import OMAStatements.S_mo_300299

open Filter MeasureTheory
open scoped Topology

private lemma arg_ne_zero_imp {lam : ℂ} {α : ℝ} (hα : 0 < α) (hle : α ≤ |lam.arg|) :
    lam ≠ 0 ∧ ∀ s : ℝ, (Real.exp s : ℂ) - lam ≠ 0 := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    subst h0
    simp only [Complex.arg_zero, abs_zero] at hle
    linarith
  refine ⟨hlam0, fun s hs => ?_⟩
  have heq : lam = ((Real.exp s : ℝ) : ℂ) := (sub_eq_zero.mp hs).symm
  have harg : lam.arg = 0 := by
    rw [heq]
    exact Complex.arg_ofReal_of_nonneg (Real.exp_pos s).le
  rw [harg, abs_zero] at hle
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα hle t ht ⟨z, hz⟩
  obtain ⟨hlam0, hden⟩ := arg_ne_zero_imp hα hle
  have hlam_norm : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hcont : Continuous (OMA.S_mo_300299.integrand lam t) := by
    unfold OMA.S_mo_300299.integrand
    refine Continuous.div ?_ ?_ hden
    · exact Complex.continuous_exp.comp (by fun_prop)
    · exact (Complex.continuous_ofReal.comp Real.continuous_exp).sub continuous_const
  let err : ℝ → ℂ := fun s =>
    Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * (Real.exp s : ℂ) /
      (lam * ((Real.exp s : ℂ) - lam))
  have hcont_err : Continuous err := by
    refine Continuous.div ?_ ?_ (fun s => mul_ne_zero hlam0 (hden s))
    · exact (Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp Real.continuous_exp)
    · exact continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_exp).sub continuous_const)
  have hdecomp : ∀ s : ℝ, OMA.S_mo_300299.integrand lam t s =
      (-(1 / lam)) * Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) + err s := by
    intro s
    have hd1 := hden s
    dsimp [OMA.S_mo_300299.integrand, err]
    field_simp [hlam0, hd1]
    ring
  have hR_ev : ∀ᶠ s in atBot, Real.exp s ≤ ‖lam‖ / 2 :=
    (Real.tendsto_exp_atBot).eventually (Iic_mem_nhds (by linarith))
  obtain ⟨R0, hR0⟩ := eventually_atBot.mp hR_ev
  let R : ℝ := min R0 0
  have hR_le0 : R ≤ 0 := min_le_right R0 0
  have herr_bound : ∀ s ≤ R, ‖err s‖ ≤ (2 / ‖lam‖ ^ 2) * Real.exp s := by
    intro s hs
    have hexp_le : Real.exp s ≤ ‖lam‖ / 2 := hR0 s (le_trans hs (min_le_left R0 0))
    have hden_lb : ‖lam‖ / 2 ≤ ‖(Real.exp s : ℂ) - lam‖ := by
      have htri := norm_sub_norm_le lam (Real.exp s : ℂ)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)] at htri
      linarith
    have hden_pos : 0 < ‖lam‖ * (‖lam‖ / 2) := by positivity
    have hden_le : ‖lam‖ * (‖lam‖ / 2) ≤ ‖lam * ((Real.exp s : ℂ) - lam)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hden_lb hlam_norm.le
    have hnum_norm : ‖Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * (Real.exp s : ℂ)‖ =
        Real.exp s := by
      have he1 : (t : ℂ) * Complex.I * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, he1, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
    dsimp [err]
    rw [norm_div, hnum_norm]
    calc Real.exp s / ‖lam * ((Real.exp s : ℂ) - lam)‖
      _ ≤ Real.exp s / (‖lam‖ * (‖lam‖ / 2)) :=
          div_le_div_of_nonneg_left (Real.exp_pos s).le hden_pos hden_le
      _ = (2 / ‖lam‖ ^ 2) * Real.exp s := by field_simp [hlam_norm.ne']
  have herr_int_bound : ∀ a b : ℝ, a ≤ b → b ≤ R →
      ‖∫ s in a..b, err s‖ ≤ (2 / ‖lam‖ ^ 2) * Real.exp b := by
    intro a b hab hbR
    have h1 : ‖∫ s in a..b, err s‖ ≤ ∫ s in a..b, ‖err s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ s in a..b, ‖err s‖ ≤ ∫ s in a..b, (2 / ‖lam‖ ^ 2) * Real.exp s := by
      refine intervalIntegral.integral_mono_on hab (hcont_err.norm.intervalIntegrable a b)
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable a b) fun s hs => ?_
      exact herr_bound s (le_trans hs.2 hbR)
    have h3 : ∫ s in a..b, (2 / ‖lam‖ ^ 2) * Real.exp s =
        (2 / ‖lam‖ ^ 2) * (Real.exp b - Real.exp a) := by
      rw [intervalIntegral.integral_const_mul, integral_exp]
    have h4 : (2 / ‖lam‖ ^ 2) * (Real.exp b - Real.exp a) ≤ (2 / ‖lam‖ ^ 2) * Real.exp b := by
      have hpa : 0 < Real.exp a := Real.exp_pos a
      have hc : 0 ≤ 2 / ‖lam‖ ^ 2 := by positivity
      nlinarith
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hbdd : ∃ M : ℝ, ∀ᶠ a in atBot, ‖∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s‖ ≤ M := by
      refine ⟨‖z‖ + 1, ?_⟩
      filter_upwards [hz.eventually (Metric.ball_mem_nhds z one_pos)] with a ha
      have ha' : ‖(∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s) - z‖ < 1 := by
        simpa [dist_eq_norm] using ha
      have := norm_sub_norm_le (∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s) z
      linarith
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨A0, hA0⟩ := eventually_atBot.mp hM
    let I0 : ℂ := ∫ s in R..0, OMA.S_mo_300299.integrand lam 0 s
    let C0 : ℝ := (2 / ‖lam‖ ^ 2) * Real.exp R + ‖I0‖ + M
    let a : ℝ := min (min R A0) (R - (C0 + 1) * ‖lam‖)
    have haR : a ≤ R := le_trans (min_le_left _ _) (min_le_left _ _)
    have haA0 : a ≤ A0 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ha_far : (C0 + 1) * ‖lam‖ ≤ R - a := by
      have : a ≤ R - (C0 + 1) * ‖lam‖ := min_le_right _ _
      linarith
    have hMa : ‖∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s‖ ≤ M := hA0 a haA0
    have hsplit : ∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s =
        (∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s) + I0 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a R) (hcont.intervalIntegrable R 0)).symm
    have heq_aR : ∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s =
        (R - a) • (-(1 / lam)) + ∫ s in a..R, err s := by
      have hcongr : ∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s =
          ∫ s in a..R, ((-(1 / lam)) * Complex.exp ((0 : ℂ) * Complex.I * (s : ℂ)) + err s) :=
        intervalIntegral.integral_congr fun s _ => hdecomp s
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (f := fun s : ℝ => -(1 / lam) * Complex.exp ((0 : ℂ) * Complex.I * (s : ℂ)))
        (g := err)
        ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable a R)
        (hcont_err.intervalIntegrable a R)
      rw [hcongr]
      change ∫ s in a..R, (fun x => -(1 / lam) * Complex.exp ((0 : ℂ) * Complex.I * (x : ℂ))) s + err s = _
      rw [hadd]
      simp only [zero_mul, Complex.exp_zero, mul_one, intervalIntegral.integral_const]
    have hmain_norm : C0 + 1 ≤ ‖(R - a) • (-(1 / lam))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr haR), norm_neg, norm_div,
        norm_one]
      calc C0 + 1 = ((C0 + 1) * ‖lam‖) * (1 / ‖lam‖) := by field_simp [hlam_norm.ne']
        _ ≤ (R - a) * (1 / ‖lam‖) :=
            mul_le_mul_of_nonneg_right ha_far (by positivity)
    have herr_aR : ‖∫ s in a..R, err s‖ ≤ (2 / ‖lam‖ ^ 2) * Real.exp R :=
      herr_int_bound a R haR le_rfl
    have htri1 : ‖(R - a) • (-(1 / lam))‖ - ‖∫ s in a..R, err s‖ ≤
        ‖∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s‖ := by
      rw [heq_aR]
      have := norm_add_le ((R - a) • (-(1 / lam)) + ∫ s in a..R, err s) (-∫ s in a..R, err s)
      simp only [add_neg_cancel_right, norm_neg] at this
      linarith
    have htri2 : ‖∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s‖ - ‖I0‖ ≤
        ‖∫ s in a..0, OMA.S_mo_300299.integrand lam 0 s‖ := by
      rw [hsplit]
      have := norm_add_le ((∫ s in a..R, OMA.S_mo_300299.integrand lam 0 s) + I0) (-I0)
      simp only [add_neg_cancel_right, norm_neg] at this
      linarith
    linarith
  · have hε : 0 < 1 / (‖lam‖ * t) := by positivity
    obtain ⟨B0, hB0⟩ := eventually_atBot.mp (hz.eventually (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * ‖lam‖ * t))))
    let epsErr := 1 / (2 * ‖lam‖ * t)
    have hR1_ev : ∀ᶠ s in atBot, Real.exp s ≤ epsErr * ‖lam‖ ^ 2 / 4 :=
      (Real.tendsto_exp_atBot).eventually (Iic_mem_nhds (by positivity))
    obtain ⟨R1, hR1⟩ := eventually_atBot.mp hR1_ev
    let B : ℝ := min (min B0 R) R1
    obtain ⟨k, hk⟩ := exists_nat_gt (-(B * t) / (2 * Real.pi) + 1)
    let a : ℝ := -(2 * (k : ℝ) * Real.pi / t)
    let b : ℝ := -((2 * (k : ℝ) + 1) * Real.pi / t)
    have hba : b ≤ a := by
      dsimp [a, b]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
    have haB : a ≤ B := by
      dsimp [a]
      have hkt : -(B * t) < 2 * (k : ℝ) * Real.pi := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (by linarith : -(B * t) / (2 * Real.pi) < k)
        linarith
      rw [neg_le]
      exact (le_div_iff₀ ht_pos).mpr (by linarith : -B * t ≤ 2 * (k : ℝ) * Real.pi)
    have haB0 : a ≤ B0 := le_trans haB (le_trans (min_le_left _ _) (min_le_left _ _))
    have haR : a ≤ R := le_trans haB (le_trans (min_le_left _ _) (min_le_right _ _))
    have haR1 : a ≤ R1 := le_trans haB (min_le_right _ _)
    have hbB0 : b ≤ B0 := le_trans hba haB0
    have hda : dist (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) z < 1 / (2 * ‖lam‖ * t) := hB0 a haB0
    have hdb : dist (∫ s in b..0, OMA.S_mo_300299.integrand lam t s) z < 1 / (2 * ‖lam‖ * t) := hB0 b hbB0
    have hdist_ba : ‖∫ s in b..a, OMA.S_mo_300299.integrand lam t s‖ < 1 / (‖lam‖ * t) := by
      have hsub : ∫ s in b..a, OMA.S_mo_300299.integrand lam t s =
          (∫ s in b..0, OMA.S_mo_300299.integrand lam t s) -
            (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable b a) (hcont.intervalIntegrable a 0)
        exact eq_sub_of_add_eq hadd
      rw [hsub, ← dist_eq_norm]
      have := dist_triangle_right (∫ s in b..0, OMA.S_mo_300299.integrand lam t s)
        (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) z
      have h12 : 1 / (2 * ‖lam‖ * t) + 1 / (2 * ‖lam‖ * t) = 1 / (‖lam‖ * t) := by ring
      linarith
    have heq_ba : ∫ s in b..a, OMA.S_mo_300299.integrand lam t s =
        (-(1 / lam)) * (∫ s in b..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) +
          ∫ s in b..a, err s := by
      have hcongr : ∫ s in b..a, OMA.S_mo_300299.integrand lam t s =
          ∫ s in b..a, ((-(1 / lam)) * Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) + err s) :=
        intervalIntegral.integral_congr fun s _ => hdecomp s
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (f := fun s : ℝ => -(1 / lam) * Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)))
        (g := err)
        ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable b a)
        (hcont_err.intervalIntegrable b a)
      have hmul := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (-(1 / lam))
        (fun s : ℝ => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) (a := b) (b := a)
      rw [hcongr]
      change ∫ s in b..a, (fun x => -(1 / lam) * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) s + err s = _
      rw [hadd, hmul]
    have hftc : ∫ s in b..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) =
        (Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) -
          Complex.exp ((t : ℂ) * Complex.I * (b : ℂ))) / ((t : ℂ) * Complex.I) := by
      have hti : (t : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') Complex.I_ne_zero
      let F : ℝ → ℂ := fun s => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / ((t : ℂ) * Complex.I)
      have hderiv : ∀ s ∈ Set.uIcc b a, HasDerivAt F (Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) s := by
        intro s _
        have hs1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have hs2 : HasDerivAt (fun x : ℝ => (t : ℂ) * Complex.I * (x : ℂ)) ((t : ℂ) * Complex.I) s := by
          simpa using hs1.const_mul ((t : ℂ) * Complex.I)
        have hs3 := (Complex.hasDerivAt_exp _).comp s hs2
        have hs4 := hs3.div_const ((t : ℂ) * Complex.I)
        have hs4_eq : Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * ((t : ℂ) * Complex.I) /
            ((t : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) :=
          mul_div_cancel_right₀ _ hti
        rw [hs4_eq] at hs4
        exact hs4
      have hint : IntervalIntegrable (fun s => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) volume b a :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable b a
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      dsimp [F] at hres
      rw [hres, sub_div]
    have hexp_a : Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) = 1 := by
      have harg : (t : ℂ) * Complex.I * (a : ℂ) = -((k : ℂ) * (2 * Real.pi * Complex.I)) := by
        dsimp [a]
        push_cast
        field_simp [ht_pos.ne']
      rw [harg, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    have hexp_b : Complex.exp ((t : ℂ) * Complex.I * (b : ℂ)) = -1 := by
      have harg : (t : ℂ) * Complex.I * (b : ℂ) =
          -((k : ℂ) * (2 * Real.pi * Complex.I)) - Real.pi * Complex.I := by
        dsimp [b]
        push_cast
        field_simp [ht_pos.ne']
        ring
      rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
        Complex.exp_nat_mul_two_pi_mul_I, inv_one, one_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hosc_norm : ‖(-(1 / lam)) * (∫ s in b..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)))‖ =
        2 / (‖lam‖ * t) := by
      rw [hftc, hexp_a, hexp_b, norm_mul, norm_neg, norm_div, norm_one, norm_div]
      have hsub2 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by norm_num
      have hti_norm : ‖(t : ℂ) * Complex.I‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
          Complex.norm_I, mul_one]
      rw [hsub2, hti_norm]
      field_simp [hlam_norm.ne', ht_pos.ne']
    have herr_ba : ‖∫ s in b..a, err s‖ ≤ 1 / (2 * ‖lam‖ * t) := by
      have h1 := herr_int_bound b a hba haR
      have hexp_a_le : Real.exp a ≤ epsErr * ‖lam‖ ^ 2 / 4 := hR1 a haR1
      have h2 : (2 / ‖lam‖ ^ 2) * Real.exp a ≤ (2 / ‖lam‖ ^ 2) * (epsErr * ‖lam‖ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hexp_a_le (by positivity)
      have h3 : (2 / ‖lam‖ ^ 2) * (epsErr * ‖lam‖ ^ 2 / 4) = 1 / (4 * ‖lam‖ * t) := by
        dsimp [epsErr]
        field_simp [hlam_norm.ne', ht_pos.ne']
      have h14 : 1 / (4 * ‖lam‖ * t) ≤ 1 / (2 * ‖lam‖ * t) := by
        have hpos_lt : 0 < ‖lam‖ * t := mul_pos hlam_norm ht_pos
        rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
        linarith
      linarith
    have hlow : 2 / (‖lam‖ * t) - 1 / (2 * ‖lam‖ * t) ≤
        ‖∫ s in b..a, OMA.S_mo_300299.integrand lam t s‖ := by
      rw [heq_ba]
      have htri := norm_add_le
        ((-(1 / lam)) * (∫ s in b..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) +
          ∫ s in b..a, err s)
        (-(∫ s in b..a, err s))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    have hgap : 1 / (‖lam‖ * t) < 2 / (‖lam‖ * t) - 1 / (2 * ‖lam‖ * t) := by
      have : 0 < 1 / (2 * ‖lam‖ * t) := by positivity
      have heq : 2 / (‖lam‖ * t) - 1 / (2 * ‖lam‖ * t) =
          1 / (‖lam‖ * t) + 1 / (2 * ‖lam‖ * t) := by ring
      linarith
    linarith
