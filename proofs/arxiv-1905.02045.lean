import OMAStatements.S_arxiv_1905_02045
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω_ne : ω ≠ 0 := hω 0 (by norm_num)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  have hslit_s : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 : ℂ) - ω⁻¹ * (s : ℂ) ∈ Complex.slitPlane := by
    intro s hs0 hs1
    rw [Complex.mem_slitPlane_iff]
    by_cases him : ((1 : ℂ) - ω⁻¹ * (s : ℂ)).im = 0
    · left
      by_cases hs : s = 0
      · subst hs; simp
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
        have hinv_im : (ω⁻¹).im = 0 := by
          simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_add, zero_sub, neg_eq_zero] at him
          exact (mul_eq_zero.mp him).resolve_right hs
        have hω_im : ω.im = 0 := by
          rw [Complex.inv_im] at hinv_im
          have hns : 0 < Complex.normSq ω := Complex.normSq_pos.mpr hω_ne
          have := div_eq_zero_iff.mp hinv_im
          rcases this with h | h
          · linarith
          · linarith
        have hω_eq : ω = (ω.re : ℂ) := by apply Complex.ext <;> simp [hω_im]
        have hω_gt1 : 1 < ω.re := by
          by_contra hle
          push Not at hle
          exact hω ω.re hle hω_eq
        have hinv_re : (ω⁻¹).re = (ω.re)⁻¹ := by
          conv_lhs => rw [hω_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hinv_re]
        have hlt : (ω.re)⁻¹ * s < 1 := by
          have h1 : (ω.re)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hω_gt1)
          have h2 : (ω.re)⁻¹ * s ≤ (ω.re)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
          linarith
        linarith
    · exact Or.inr him
  have hslit_t : ∀ t : ℝ, 0 ≤ t →
      (1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ) ∈ Complex.slitPlane := by
    intro t ht
    refine hslit_s (Real.exp (-(2 * Real.pi * t))) (Real.exp_pos _).le ?_
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hden_ne : ∀ t : ℝ, 0 ≤ t → ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
    intro t ht heq
    have h1 : ω * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := sub_eq_zero.mp heq
    have hexp_ne : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos (2 * Real.pi * t)).ne'
    have h2 : ω = (Real.exp (-(2 * Real.pi * t)) : ℂ) := by
      rw [Real.exp_neg, Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_left h1
    exact hω (Real.exp (-(2 * Real.pi * t))) (Real.exp_le_one_iff.mpr (by nlinarith)) h2
  let f : ℝ → ℂ := fun t => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)
  let F : ℝ → ℂ := fun t =>
    (1 / (2 * (Real.pi : ℂ))) *
      Complex.log (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))
  have hF_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (f t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ => (((-(2 * Real.pi) : ℝ) : ℂ) * (x : ℂ)))
        (((-(2 * Real.pi) : ℝ) : ℂ) * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((-(2 * Real.pi) : ℝ) : ℂ)
    have hexp : HasDerivAt (fun x : ℝ => (Real.exp (-(2 * Real.pi * x)) : ℂ))
        ((Real.exp (-(2 * Real.pi * t)) : ℂ) * ((-(2 * Real.pi) : ℝ) : ℂ)) t := by
      have h1 := hlin.cexp
      have hfun : (fun x : ℝ => (Real.exp (-(2 * Real.pi * x)) : ℂ)) =
          fun x : ℝ => Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * (x : ℂ)) := by
        ext x
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      have hval : Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * (t : ℂ)) *
          (((-(2 * Real.pi) : ℝ) : ℂ) * 1) =
          (Real.exp (-(2 * Real.pi * t)) : ℂ) * ((-(2 * Real.pi) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        ring
      rw [hfun, ← hval]
      exact h1
    have hu : HasDerivAt (fun x : ℝ => (1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * x)) : ℂ))
        (0 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℂ) * ((-(2 * Real.pi) : ℝ) : ℂ))) t :=
      (hasDerivAt_const t (1 : ℂ)).sub (hexp.const_mul ω⁻¹)
    have hlog : HasDerivAt
        (fun x : ℝ => Complex.log ((1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * x)) : ℂ)))
        ((0 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℂ) * ((-(2 * Real.pi) : ℝ) : ℂ))) /
          (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))) t := by
      have hcomp := (((Complex.hasDerivAt_log (hslit_t t ht)).hasFDerivAt.restrictScalars ℝ).comp
        t hu.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, div_eq_mul_inv] using hcomp
    have hF' := hlog.const_mul (1 / (2 * (Real.pi : ℂ)))
    have hval : (1 / (2 * (Real.pi : ℂ))) *
        ((0 - ω⁻¹ * ((Real.exp (-(2 * Real.pi * t)) : ℂ) * ((-(2 * Real.pi) : ℝ) : ℂ))) /
          (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))) = f t := by
      dsimp [f]
      have hu_ne : (1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ) ≠ 0 :=
        Complex.slitPlane_ne_zero (hslit_t t ht)
      have hexp_mul : (Real.exp (-(2 * Real.pi * t)) : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      have hdn := hden_ne t ht
      have hneg : ((-(2 * Real.pi) : ℝ) : ℂ) = -(2 * (Real.pi : ℂ)) := by push_cast; ring
      rw [hneg]
      set e : ℂ := (Real.exp (-(2 * Real.pi * t)) : ℂ)
      set E : ℂ := (Real.exp (2 * Real.pi * t) : ℂ)
      have hstep : 1 / (2 * (Real.pi : ℂ)) * ((0 - ω⁻¹ * (e * -(2 * (Real.pi : ℂ)))) / (1 - ω⁻¹ * e)) =
          (ω⁻¹ * e) / (1 - ω⁻¹ * e) := by
        field_simp [hpi_ne, hu_ne]
        congr 1
        ring
      rw [hstep, div_eq_div_iff hu_ne hdn]
      have h1 : ω⁻¹ * e * (ω * E - 1) = (ω⁻¹ * ω) * (e * E) - ω⁻¹ * e := by ring
      rw [h1, inv_mul_cancel₀ hω_ne, hexp_mul, mul_one, one_mul]
    rw [← hval]
    exact hF'
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hg_cont : ContinuousOn (fun s : ℝ => ‖(1 : ℂ) - ω⁻¹ * (s : ℂ)‖) (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    obtain ⟨s0, hs0_mem, hs0_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hg_cont
    let m : ℝ := ‖(1 : ℂ) - ω⁻¹ * (s0 : ℂ)‖
    have hm_pos : 0 < m :=
      norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hslit_s s0 hs0_mem.1 hs0_mem.2))
    have hω_norm : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
    have hbound : IntegrableOn (fun t : ℝ => (1 / (‖ω‖ * m)) * Real.exp (-(2 * Real.pi) * t))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * Real.pi) < 0) 0).const_mul _
    have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
      refine continuousOn_const.div ?_ (fun t ht => hden_ne t (le_of_lt ht))
      fun_prop
    refine hbound.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hexp_mem : Real.exp (-(2 * Real.pi * t)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    have hm_le : m ≤ ‖(1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)‖ := hs0_min hexp_mem
    have hfac : ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 =
        ω * (Real.exp (2 * Real.pi * t) : ℂ) *
          (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)) := by
      have hexp_mul : (Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-(2 * Real.pi * t)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      have h1 : ω * (Real.exp (2 * Real.pi * t) : ℂ) * (ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)) = 1 := by
        calc ω * (Real.exp (2 * Real.pi * t) : ℂ) * (ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))
            = (ω * ω⁻¹) * ((Real.exp (2 * Real.pi * t) : ℂ) * (Real.exp (-(2 * Real.pi * t)) : ℂ)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hω_ne, hexp_mul, mul_one]
      linear_combination h1
    dsimp [f]
    rw [one_div, norm_inv, hfac, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hprod_le : ‖ω‖ * Real.exp (2 * Real.pi * t) * m ≤
        ‖ω‖ * Real.exp (2 * Real.pi * t) *
          ‖(1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    have hinv_le : (‖ω‖ * Real.exp (2 * Real.pi * t) *
        ‖(1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)‖)⁻¹ ≤
        (‖ω‖ * Real.exp (2 * Real.pi * t) * m)⁻¹ :=
      inv_anti₀ (by positivity) hprod_le
    refine le_trans hinv_le (le_of_eq ?_)
    have hneg_eq : -(2 * Real.pi) * t = -(2 * Real.pi * t) := by ring
    rw [hneg_eq, Real.exp_neg]
    field_simp [hω_norm.ne', hm_pos.ne', (Real.exp_pos (2 * Real.pi * t)).ne']
  have h1 : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, f t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hF_tend : Tendsto F atTop (𝓝 (0 : ℂ)) := by
    have hexp_zero : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop (𝓝 (0 : ℝ)) := by
      have hneg : Tendsto (fun t : ℝ => -(2 * Real.pi) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hcomp := Real.tendsto_exp_atBot.comp hneg
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply]
      congr 1; ring
    have hu_tend : Tendsto (fun t : ℝ => (1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ))
        atTop (𝓝 (1 : ℂ)) := by
      have hC : Tendsto (fun t : ℝ => (Real.exp (-(2 * Real.pi * t)) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hexp_zero
      simpa using tendsto_const_nhds.sub (hC.const_mul ω⁻¹)
    have hlog_tend : Tendsto (fun t : ℝ => Complex.log (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi * t)) : ℂ)))
        atTop (𝓝 (0 : ℂ)) := by
      have hcont : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (by simp [Complex.mem_slitPlane_iff] : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt
      simpa [Function.comp_def, Complex.log_one] using hcont.tendsto.comp hu_tend
    simpa [F] using hlog_tend.const_mul (1 / (2 * (Real.pi : ℂ)))
  have h2 : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, f t) atTop (𝓝 (-F 0)) := by
    have hsub : Tendsto (fun b : ℝ => F b - F 0) atTop (𝓝 (-F 0)) := by
      simpa using hF_tend.sub (tendsto_const_nhds (x := F 0))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hftc : ∫ t in (0 : ℝ)..b, f t = F b - F 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le hb] at ht
        exact hF_deriv t ht.1
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
        exact hint.mono_set fun t ht => ht.1
    exact hftc.symm
  have hres : ∫ t in Set.Ioi (0 : ℝ), f t = -F 0 := tendsto_nhds_unique h1 h2
  rw [hres]
  dsimp [F]
  simp only [mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  ring
