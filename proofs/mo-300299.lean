import OMAStatements.S_mo_300299
import Mathlib

theorem OMA.osc_231 (t : ℝ) (ht : 0 ≤ t) : ∃ T : ℝ, 0 < T ∧ ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ,
    ‖∫ s in (a - T)..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))‖ = K := by
  rcases ht.lt_or_eq with ht | ht
  · refine ⟨Real.pi / t, by positivity, 2 / t, by positivity, fun a => ?_⟩
    have hc : (t : ℂ) * Complex.I ≠ 0 := by
      simp [ht.ne']
    rw [integral_exp_mul_complex hc]
    have h1 : (t : ℂ) * Complex.I * ((a - Real.pi / t : ℝ) : ℂ) =
        (t : ℂ) * Complex.I * (a : ℂ) + (-(Real.pi : ℂ) * Complex.I) := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      ring
    rw [h1, Complex.exp_add]
    have h2 : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [h2, mul_neg_one, sub_neg_eq_add, ← two_mul, norm_div, norm_mul,
      show (t : ℂ) * Complex.I * (a : ℂ) = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    norm_num
  · subst ht
    refine ⟨1, one_pos, 1, one_pos, fun a => ?_⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα hle t ht ⟨z, hz⟩
  have harg : lam.arg ≠ 0 := by
    intro h; rw [h, abs_zero] at hle; linarith
  have hne : ∀ s : ℝ, (Real.exp s : ℂ) - lam ≠ 0 := by
    intro s h
    apply harg
    rw [← sub_eq_zero.1 h]
    exact Complex.arg_ofReal_of_nonneg (Real.exp_pos s).le
  have hlam : lam ≠ 0 := by
    intro h; apply harg; rw [h, Complex.arg_zero]
  set L := ‖lam‖ with hL
  have hLpos : 0 < L := norm_pos_iff.2 hlam
  have hcont : Continuous (OMA.S_mo_300299.integrand lam t) := by
    unfold OMA.S_mo_300299.integrand
    exact Continuous.div (by fun_prop) (by fun_prop) hne
  have hcont2 : Continuous fun s : ℝ => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam := by
    fun_prop
  obtain ⟨T, hT, K, hK, hKa⟩ := OMA.osc_231 t ht
  -- difference tends to zero
  have hdiff : Filter.Tendsto (fun a : ℝ => (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) -
      ∫ s in (a - T)..0, OMA.S_mo_300299.integrand lam t s) Filter.atBot (nhds 0) := by
    have := hz.sub (hz.comp (Filter.tendsto_atBot_add_const_right _ (-T) Filter.tendsto_id))
    simpa [sub_eq_add_neg] using this
  have hev1 := (hdiff.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < K / (2 * L) by
    rw [norm_zero]; positivity))
  have hev2 := Real.tendsto_exp_atBot.eventually
    (gt_mem_nhds (show (0 : ℝ) < min (L / 2) (K * L / (4 * T)) by positivity))
  obtain ⟨a, ha1, ha2⟩ := (hev1.and hev2).exists
  have hea1 : Real.exp a < L / 2 := lt_of_lt_of_le ha2 (min_le_left _ _)
  have hea2 : Real.exp a < K * L / (4 * T) := lt_of_lt_of_le ha2 (min_le_right _ _)
  -- rewrite the difference
  have hsplit : (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) -
      ∫ s in (a - T)..0, OMA.S_mo_300299.integrand lam t s =
      -((∫ s in (a - T)..a, (OMA.S_mo_300299.integrand lam t s +
        Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam)) -
        (∫ s in (a - T)..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) / lam) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := a - T) (b := a) (c := 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have hadd := intervalIntegral.integral_add (a := a - T) (b := a)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have hdiv := intervalIntegral.integral_div (μ := MeasureTheory.volume) (a := a - T) (b := a) lam
      (fun s : ℝ => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)))
    rw [← hadj, hadd, hdiv]
    ring
  have hbound : ‖∫ s in (a - T)..a, (OMA.S_mo_300299.integrand lam t s +
        Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam)‖ ≤
      (2 * Real.exp a / L ^ 2) * |a - (a - T)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le (by linarith)] at hs
    have hsa : Real.exp s ≤ Real.exp a := Real.exp_le_exp.2 hs.2
    have hd : L / 2 ≤ ‖(Real.exp s : ℂ) - lam‖ := by
      have := norm_sub_norm_le lam (Real.exp s : ℂ)
      rw [norm_sub_rev lam] at this
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le] at this
      linarith
    have heq : OMA.S_mo_300299.integrand lam t s +
        Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam =
        Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * (Real.exp s : ℂ) /
          (((Real.exp s : ℂ) - lam) * lam) := by
      unfold OMA.S_mo_300299.integrand
      rw [div_add_div _ _ (hne s) hlam]
      congr 1
      ring
    rw [heq, norm_div, norm_mul, norm_mul,
      show (t : ℂ) * Complex.I * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos s).le, one_mul, ← hL]
    rw [div_le_iff₀ (mul_pos (norm_pos_iff.2 (hne s)) hLpos)]
    calc Real.exp s ≤ Real.exp a := hsa
      _ = (2 * Real.exp a / L ^ 2) * (L / 2 * L) := by field_simp
      _ ≤ (2 * Real.exp a / L ^ 2) * (‖(Real.exp s : ℂ) - lam‖ * L) := by gcongr
  rw [show |a - (a - T)| = T by rw [sub_sub_cancel, abs_of_pos hT]] at hbound
  rw [hsplit, norm_neg] at ha1
  have hmain := norm_sub_norm_le
    ((∫ s in (a - T)..a, Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))) / lam)
    (∫ s in (a - T)..a, (OMA.S_mo_300299.integrand lam t s +
        Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam))
  rw [norm_sub_rev, norm_div, hKa, ← hL] at hmain
  have h3 : 2 * Real.exp a / L ^ 2 * T < K / (2 * L) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : Real.exp a * (4 * T) < K * L := by
      rwa [lt_div_iff₀ (by positivity)] at hea2
    nlinarith
  have h4 : K / L = K / (2 * L) + K / (2 * L) := by field_simp; ring
  linarith

