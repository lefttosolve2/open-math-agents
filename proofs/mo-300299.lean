import OMAStatements.S_mo_300299

open MeasureTheory Filter Topology

namespace Mo300299Proof

private lemma lam_ne_zero {lam : ℂ} {α : ℝ} (hα : 0 < α) (harg : α ≤ |lam.arg|) : lam ≠ 0 := by
  intro h0
  subst h0
  simp at harg
  linarith

private lemma exp_sub_lam_ne_zero {lam : ℂ} {α : ℝ} (hα : 0 < α) (harg : α ≤ |lam.arg|) (s : ℝ) :
    (Real.exp s : ℂ) - lam ≠ 0 := by
  intro h0
  have heq : lam = (Real.exp s : ℂ) := (sub_eq_zero.mp h0).symm
  rw [heq, Complex.arg_ofReal_of_nonneg (Real.exp_pos s).le] at harg
  simp at harg
  linarith

end Mo300299Proof

open Mo300299Proof in
theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα harg t ht
  rintro ⟨z, hz⟩
  have hlam : lam ≠ 0 := lam_ne_zero hα harg
  have hden : ∀ s : ℝ, (Real.exp s : ℂ) - lam ≠ 0 := exp_sub_lam_ne_zero hα harg
  -- Decompose integrand(s) = -exp(i*t*s)/lam + rem(s), where rem(s) = exp(i*t*s)*exp(s) / (lam * (exp(s) - lam))
  let mainTerm : ℝ → ℂ := fun s => -Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / lam
  let rem : ℝ → ℂ := fun s =>
    Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * (Real.exp s : ℂ) / (lam * ((Real.exp s : ℂ) - lam))
  have hdecomp : ∀ s : ℝ, OMA.S_mo_300299.integrand lam t s = mainTerm s + rem s := fun s => by
    dsimp only [OMA.S_mo_300299.integrand, mainTerm, rem]
    have h1 := hden s
    field_simp [hlam, h1]
    ring
  have hcont_main : Continuous mainTerm := by
    dsimp only [mainTerm]
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).neg.div_const lam
  have hcont_rem : Continuous rem := by
    dsimp only [rem]
    refine ((Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp Real.continuous_exp)).div ?_ ?_
    · exact continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_exp).sub continuous_const)
    · intro s; exact mul_ne_zero hlam (hden s)
  -- Show rem is integrable on Iic 0, hence ∫ s in a..0, rem s converges as a → -∞
  have hrem_int : IntegrableOn rem (Set.Iic (0 : ℝ)) := by
    -- Pick M ≤ 0 such that for s ≤ M, exp(s) ≤ ‖lam‖ / 2
    let M : ℝ := min 0 (Real.log (‖lam‖ / 2))
    have hM0 : M ≤ 0 := min_le_left _ _
    have hsplit_set : Set.Iic (0 : ℝ) = Set.Iic M ∪ Set.Ioc M 0 := (Set.Iic_union_Ioc_eq_Iic hM0).symm
    rw [hsplit_set]
    refine IntegrableOn.union ?_ ?_
    · -- On Iic M: ‖rem s‖ ≤ (2 / ‖lam‖^2) * exp(s)
      have hexp_int : IntegrableOn (fun s : ℝ => (2 / ‖lam‖ ^ 2) * Real.exp s) (Set.Iic M) := by
        have h1 : IntegrableOn (fun s : ℝ => Real.exp (1 * s)) (Set.Iic M) :=
          integrableOn_exp_mul_Iic (a := 1) (by norm_num) M
        simpa [IntegrableOn] using h1.const_mul (2 / ‖lam‖ ^ 2)
      refine hexp_int.mono' (hcont_rem.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      have hs_exp : Real.exp s ≤ ‖lam‖ / 2 := by
        have hle : s ≤ Real.log (‖lam‖ / 2) := le_trans hs (min_le_right _ _)
        calc Real.exp s ≤ Real.exp (Real.log (‖lam‖ / 2)) := Real.exp_le_exp.mpr hle
          _ = ‖lam‖ / 2 := Real.exp_log (div_pos (norm_pos_iff.mpr hlam) (by norm_num))
      have hden_ge : ‖lam‖ / 2 ≤ ‖(Real.exp s : ℂ) - lam‖ := by
        have h1 := norm_sub_norm_le lam (Real.exp s : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)] at h1
        linarith
      dsimp only [rem]
      have hexp_i : ‖Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))‖ = 1 := by
        have : (t : ℂ) * Complex.I * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_div, norm_mul, norm_mul, hexp_i, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
      have hpos1 : 0 < ‖lam‖ * (‖lam‖ / 2) := mul_pos (norm_pos_iff.mpr hlam) (div_pos (norm_pos_iff.mpr hlam) (by norm_num))
      calc Real.exp s / (‖lam‖ * ‖(Real.exp s : ℂ) - lam‖)
          ≤ Real.exp s / (‖lam‖ * (‖lam‖ / 2)) :=
            div_le_div_of_nonneg_left (Real.exp_pos s).le hpos1
              (mul_le_mul_of_nonneg_left hden_ge (norm_nonneg _))
        _ = (2 / ‖lam‖ ^ 2) * Real.exp s := by field_simp [norm_ne_zero_iff.mpr hlam]
    · exact hcont_rem.integrableOn_Ioc
  have hrem_lim : Tendsto (fun a : ℝ => ∫ s in a..0, rem s) atBot
      (𝓝 (∫ s in Set.Iic (0 : ℝ), rem s)) :=
    intervalIntegral_tendsto_integral_Iic 0 hrem_int tendsto_id
  -- Therefore ∫ s in a..0, mainTerm s must also converge as a → -∞
  have hmain_eq : ∀ a : ℝ, (∫ s in a..0, mainTerm s) =
      (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) - (∫ s in a..0, rem s) := fun a => by
    have h1 : (∫ s in a..0, OMA.S_mo_300299.integrand lam t s) =
        (∫ s in a..0, mainTerm s) + (∫ s in a..0, rem s) := by
      have heq : OMA.S_mo_300299.integrand lam t = fun s => mainTerm s + rem s := funext hdecomp
      rw [heq, intervalIntegral.integral_add (hcont_main.intervalIntegrable _ _) (hcont_rem.intervalIntegrable _ _)]
    exact eq_sub_of_add_eq h1.symm
  have hmain_lim : Tendsto (fun a : ℝ => ∫ s in a..0, mainTerm s) atBot
      (𝓝 (z - ∫ s in Set.Iic (0 : ℝ), rem s)) := by
    simp_rw [hmain_eq]
    exact hz.sub hrem_lim
  -- Case split on t = 0 vs t > 0
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · -- t = 0: ∫ s in a..0, (-1 / lam) = a / lam, whose norm is |a| / ‖lam‖ → ∞
    have hval : ∀ a : ℝ, (∫ s in a..0, mainTerm s) = (a : ℂ) / lam := fun a => by
      dsimp only [mainTerm]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        zero_sub, Complex.real_smul, Complex.ofReal_neg]
      ring
    simp_rw [hval] at hmain_lim
    have hnorm := hmain_lim.norm
    have hdiv : Tendsto (fun a : ℝ => ‖(a : ℂ) / lam‖) atBot atTop := by
      have hneg : Tendsto (fun a : ℝ => (-a) / ‖lam‖) atBot atTop :=
        tendsto_neg_atBot_atTop.atTop_div_const (norm_pos_iff.mpr hlam)
      refine hneg.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha]
    exact not_tendsto_atTop_of_tendsto_nhds hnorm hdiv
  · -- t > 0: ∫ s in a..0, -exp(i*t*s)/lam = -(1 - exp(i*t*a)) / (i*t*lam)
    have hit_ne : (t : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') Complex.I_ne_zero
    have hval : ∀ a : ℝ, (∫ s in a..0, mainTerm s) =
        -(1 - Complex.exp ((t : ℂ) * Complex.I * (a : ℂ))) / ((t : ℂ) * Complex.I * lam) := fun a => by
      let Φ : ℝ → ℂ := fun s => -Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / ((t : ℂ) * Complex.I * lam)
      have hderiv : ∀ s ∈ Set.uIcc a 0, HasDerivAt Φ (mainTerm s) s := fun s _ => by
        have h1 : HasDerivAt (fun x : ℝ => (t : ℂ) * Complex.I * (x : ℂ)) ((t : ℂ) * Complex.I * 1) s :=
          (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ((t : ℂ) * Complex.I)
        have h2 := (Complex.hasDerivAt_exp _).comp s h1
        have h3 := (h2.neg).div_const ((t : ℂ) * Complex.I * lam)
        refine h3.congr_deriv ?_
        dsimp only [mainTerm]
        field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne', Complex.I_ne_zero, hlam]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_main.intervalIntegrable _ _)]
      dsimp only [Φ]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    simp_rw [hval] at hmain_lim
    -- Evaluate along a_n = -(2*n*π)/t and b_n = -((2*n+1)*π)/t
    let aSeq : ℕ → ℝ := fun n => -(2 * (n : ℝ) * Real.pi) / t
    let bSeq : ℕ → ℝ := fun n => -((2 * (n : ℝ) + 1) * Real.pi) / t
    have ha_bot : Tendsto aSeq atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => (2 * (n : ℝ) * Real.pi) / t) atTop atTop :=
        (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const
          Real.pi_pos).atTop_div_const ht_pos)
      have h2 := tendsto_neg_atTop_atBot.comp h1
      convert h2 using 1
      ext n; dsimp only [aSeq, Function.comp_apply]; ring
    have hb_bot : Tendsto bSeq atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => ((2 * (n : ℝ) + 1) * Real.pi) / t) atTop atTop :=
        (((tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_mul_const
          Real.pi_pos).atTop_div_const ht_pos)
      have h2 := tendsto_neg_atTop_atBot.comp h1
      convert h2 using 1
      ext n; dsimp only [bSeq, Function.comp_apply]; ring
    have hlimA : Tendsto (fun n : ℕ =>
        -(1 - Complex.exp ((t : ℂ) * Complex.I * (aSeq n : ℂ))) / ((t : ℂ) * Complex.I * lam))
        atTop (𝓝 (z - ∫ s in Set.Iic (0 : ℝ), rem s)) := hmain_lim.comp ha_bot
    have hlimB : Tendsto (fun n : ℕ =>
        -(1 - Complex.exp ((t : ℂ) * Complex.I * (bSeq n : ℂ))) / ((t : ℂ) * Complex.I * lam))
        atTop (𝓝 (z - ∫ s in Set.Iic (0 : ℝ), rem s)) := hmain_lim.comp hb_bot
    have hvalA : ∀ n : ℕ,
        -(1 - Complex.exp ((t : ℂ) * Complex.I * (aSeq n : ℂ))) / ((t : ℂ) * Complex.I * lam) = 0 := fun n => by
      have hexp : (t : ℂ) * Complex.I * (aSeq n : ℂ) = (((-(n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [aSeq]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      simp
    have hvalB : ∀ n : ℕ,
        -(1 - Complex.exp ((t : ℂ) * Complex.I * (bSeq n : ℂ))) / ((t : ℂ) * Complex.I * lam) =
          -2 / ((t : ℂ) * Complex.I * lam) := fun n => by
      have hexp : (t : ℂ) * Complex.I * (bSeq n : ℂ) =
          (((-(n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
        dsimp only [bSeq]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']
        ring
      rw [hexp, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      norm_num
    simp_rw [hvalA] at hlimA
    simp_rw [hvalB] at hlimB
    have hA : z - ∫ s in Set.Iic (0 : ℝ), rem s = 0 := tendsto_nhds_unique hlimA tendsto_const_nhds
    have hB : z - ∫ s in Set.Iic (0 : ℝ), rem s = -2 / ((t : ℂ) * Complex.I * lam) :=
      tendsto_nhds_unique hlimB tendsto_const_nhds
    have hne : (-2 : ℂ) / ((t : ℂ) * Complex.I * lam) ≠ 0 :=
      div_ne_zero (by norm_num) (mul_ne_zero hit_ne hlam)
    exact hne (hB.symm.trans hA)
