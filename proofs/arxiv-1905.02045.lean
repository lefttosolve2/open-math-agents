import OMAStatements.S_arxiv_1905_02045

open OMA.S_arxiv_1905_02045
open Real MeasureTheory Filter Topology Set

namespace OMA.P_arxiv_1905_02045
end OMA.P_arxiv_1905_02045

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω' : ω.im ≠ 0 ∨ 1 < ω.re := by
    by_contra h
    push Not at h
    apply hω ω.re h.2
    apply Complex.ext <;> simp [h.1]
  have hω0 : ω ≠ 0 := fun h => hω 0 (by norm_num) (by simp [h])
  set δ := max |ω.im| (ω.re - 1) with hδ
  have hδpos : 0 < δ := by
    rcases hω' with h | h
    · exact lt_max_of_lt_left (abs_pos.mpr h)
    · exact lt_max_of_lt_right (by linarith)
  -- distance from ω to reals s ≤ 1
  have hdist : ∀ s : ℝ, s ≤ 1 → δ ≤ ‖ω - (s : ℂ)‖ := by
    intro s hs
    apply max_le
    · have := Complex.abs_im_le_norm (ω - (s : ℂ))
      simpa using this
    · have := Complex.re_le_norm (ω - (s : ℂ))
      simp at this
      linarith
  set f : ℝ → ℂ := fun t => 1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ) with hf
  set F : ℝ → ℂ := fun t => 1 / (2 * (Real.pi : ℂ)) * Complex.log (f t) with hF
  set g : ℝ → ℂ := fun t => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) with hg
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- key factorization: ω E − 1 = E (ω − E')
  have hfac : ∀ t : ℝ, ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 =
      (Real.exp (2 * Real.pi * t) : ℂ) * (ω - (Real.exp (-(2 * Real.pi * t)) : ℂ)) := by
    intro t
    have : (Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-(2 * Real.pi * t)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    linear_combination this
  have hE'le : ∀ t : ℝ, 0 ≤ t → Real.exp (-(2 * Real.pi * t)) ≤ 1 := by
    intro t ht
    rw [Real.exp_le_one_iff]; nlinarith
  have hden : ∀ t : ℝ, 0 ≤ t → ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
    intro t ht h
    rw [hfac t] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact (Real.exp_pos _).ne' (by exact_mod_cast h1)
    · have := hdist _ (hE'le t ht)
      rw [h1, norm_zero] at this
      linarith
  have hslit : ∀ t : ℝ, 0 ≤ t → f t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    rcases hω' with h | h
    · right
      simp only [hf, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_add, Complex.inv_im]
      have h1 : 0 < Real.exp (-(2 * Real.pi * t)) := Real.exp_pos _
      have h2 : 0 < Complex.normSq ω := Complex.normSq_pos.mpr hω0
      intro hc
      apply h
      have : -ω.im / Complex.normSq ω * Real.exp (-(2 * Real.pi * t)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3
      · rcases div_eq_zero_iff.mp h3 with h4 | h4
        · linarith
        · linarith
      · linarith
    · by_cases him : ω.im = 0
      · left
        have hωr : ω = (ω.re : ℂ) := by apply Complex.ext <;> simp [him]
        have hre : 0 < ω.re := by linarith
        simp only [hf]
        rw [hωr, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.ofReal_re]
        have := hE'le t ht
        have h5 : ω.re⁻¹ * Real.exp (-(2 * Real.pi * t)) < 1 := by
          rw [inv_mul_lt_iff₀ hre]; linarith
        linarith
      · right
        simp only [hf, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im,
          Complex.ofReal_re, mul_zero, zero_add, Complex.inv_im]
        have h1 : 0 < Real.exp (-(2 * Real.pi * t)) := Real.exp_pos _
        have h2 : 0 < Complex.normSq ω := Complex.normSq_pos.mpr hω0
        intro hc
        apply him
        have : -ω.im / Complex.normSq ω * Real.exp (-(2 * Real.pi * t)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h3 | h3
        · rcases div_eq_zero_iff.mp h3 with h4 | h4
          · linarith
          · linarith
        · linarith
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (g t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(2 * Real.pi * s)))
        (Real.exp (-(2 * Real.pi * t)) * (-(2 * Real.pi))) t := by
      have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).neg.exp
      simpa using this
    have h2 := ((h1.ofReal_comp).const_mul ω⁻¹).const_sub 1
    have h3 := (h2.clog_real (hslit t ht)).const_mul (1 / (2 * (Real.pi : ℂ)))
    have hft : f t ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have hd := hden t ht
    have hEE : (Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-(2 * Real.pi * t)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e : g t = 1 / (2 * (Real.pi : ℂ)) * (-(ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) * -(2 * Real.pi) : ℝ) : ℂ)) /
        (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))) := by
      simp only [hf] at hft
      show 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) = _
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      field_simp
      have hne : ω - (Real.exp (-(2 * Real.pi * t)) : ℂ) ≠ 0 := by
        intro h0
        have := hdist _ (hE'le t ht)
        rw [h0, norm_zero] at this
        linarith
      rw [eq_div_iff hne]
      linear_combination (-ω) * hEE
    rw [e]
    exact h3
  -- integrability of g on (0, ∞)
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ δ⁻¹ * Real.exp (-(2 * Real.pi) * t) := by
    intro t ht
    simp only [hg, one_div, norm_inv]
    rw [hfac t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hdist _ (hE'le t ht)
    have h2 : Real.exp (-(2 * Real.pi) * t) = (Real.exp (2 * Real.pi * t))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2, ← mul_inv]
    apply inv_anti₀ (by positivity)
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hcontg : ContinuousOn g (Set.Ioi 0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    simp only [hg]
    refine ContinuousAt.div (f := fun _ => (1 : ℂ))
      (g := fun t => ω * ((Real.exp (2 * Real.pi * t) : ℝ) : ℂ) - 1) continuousAt_const ?_
      (hden t (le_of_lt ht))
    fun_prop
  have hint : IntegrableOn g (Set.Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hpi).const_mul δ⁻¹)
      (hcontg.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    exact hbound t (le_of_lt ht)
  -- limit at infinity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpi)
    have h2 : Tendsto f atTop (𝓝 1) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp h1).const_mul ω⁻¹ |>.const_sub 1
      simpa [hf] using this
    have h3 := ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h2).const_mul
      (1 / (2 * (Real.pi : ℂ)))
    simpa [hF] using h3
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hderiv 0 le_rfl).continuousAt.continuousWithinAt) (fun t ht => hderiv t (le_of_lt ht)) hint hlim
  show ∫ t in Set.Ioi (0 : ℝ), g t = _
  rw [hmain]
  simp only [hF, hf, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  ring
