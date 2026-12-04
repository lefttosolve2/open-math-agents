import OMAStatements.S_mo_356870
import Mathlib

open MeasureTheory Filter
open OMA.S_mo_356870

private theorem key (d : ℕ) (hd : 1 ≤ d) (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : Vec d, ‖ω‖ = Real.sqrt d ∧ 1 / 2 ≤ ‖charFun μ ω‖ := by
  have hint : ∀ j : Fin d, Integrable (fun x : Vec d => (x j) ^ 2) μ := by
    intro j
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [h] with x hx
      have h1 : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
      have h2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith
  have hsum : ∑ j : Fin d, ∫ x, (x j) ^ 2 ∂μ ≤ 1 := by
    rw [← integral_finsetSum _ (fun j _ => hint j)]
    have : ∫ x, ∑ j : Fin d, (x j) ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun j _ => hint j)) (integrable_const _)
      filter_upwards [h] with x hx
      rw [← EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg x]
    simpa using this
  obtain ⟨j, hj⟩ : ∃ j : Fin d, ∫ x, (x j) ^ 2 ∂μ ≤ 1 / d := by
    by_contra hc
    push Not at hc
    have : ∑ _j : Fin d, (1 / (d : ℝ)) < ∑ j : Fin d, ∫ x, (x j) ^ 2 ∂μ := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
      · intro j _; exact hc j
    simp at this
    have hd' : (d : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hd'] at this
    linarith
  refine ⟨EuclideanSpace.single j (Real.sqrt d), ?_, ?_⟩
  · simp
  · have hre : (charFun μ (EuclideanSpace.single j (Real.sqrt d))).re
        = ∫ x, Real.cos (Real.sqrt d * x j) ∂μ := by
      rw [charFun_apply]
      have hi : Integrable (fun x : Vec d =>
          Complex.exp (↑(inner ℝ x (EuclideanSpace.single j (Real.sqrt d))) * Complex.I)) μ := by
        refine Integrable.of_bound (C := 1) ?_ ?_
        · exact (Continuous.aestronglyMeasurable (by fun_prop))
        · exact ae_of_all _ (fun x => by
            rw [Complex.norm_exp_ofReal_mul_I])
      rw [← RCLike.re_to_complex, ← integral_re hi]
      congr 1
      funext x
      rw [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re, EuclideanSpace.inner_single_right]
      simp
    have hcos : ∫ x, (1 - (d : ℝ) / 2 * (x j) ^ 2) ∂μ ≤ ∫ x, Real.cos (Real.sqrt d * x j) ∂μ := by
      apply integral_mono ((integrable_const _).sub ((hint j).const_mul _))
      · refine Integrable.of_bound (C := 1) ?_ ?_
        · exact (Continuous.aestronglyMeasurable (by fun_prop))
        · exact ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      · intro x
        have := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt d * x j)
        have hs : (Real.sqrt d * x j) ^ 2 = d * (x j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        rw [hs] at this
        simp only [Pi.sub_apply]
        linarith
    rw [integral_sub (integrable_const _) ((hint j).const_mul _), integral_const_mul] at hcos
    simp at hcos
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have : (d : ℝ) / 2 * ∫ x, (x j) ^ 2 ∂μ ≤ 1 / 2 := by
      calc (d : ℝ) / 2 * ∫ x, (x j) ^ 2 ∂μ ≤ (d : ℝ) / 2 * (1 / d) := by gcongr
        _ = 1 / 2 := by field_simp
    calc (1 : ℝ) / 2 ≤ (charFun μ (EuclideanSpace.single j (Real.sqrt d))).re := by
          rw [hre]; linarith
      _ ≤ ‖charFun μ (EuclideanSpace.single j (Real.sqrt d))‖ := Complex.re_le_norm _

private theorem noDecay (D : ℕ) (μ : (d : ℕ) → Measure (Vec d)) (radius : ℕ → ℝ) (bound : ℝ → ℝ)
    (hU : UnitBallProbabilities D μ) (hB : DecayBound D μ radius bound)
    (hev : ∀ᶠ d : ℕ in atTop, radius d ≤ Real.sqrt d ∧ bound (Real.sqrt d) < 1 / 2) : False := by
  obtain ⟨d, ⟨hr, hb⟩, hdD, hd1⟩ :=
    (hev.and ((eventually_ge_atTop D).and (eventually_ge_atTop 1))).exists
  obtain ⟨hP, hball⟩ := hU d hdD
  obtain ⟨ω, hω, hc⟩ := key d hd1 (μ d) hball
  have := hB d hdD ω (hω ▸ hr)
  rw [hω] at this
  linarith

private theorem sqrtTop : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  have hSE : ∀ C : ℝ, ∀ᶠ d : ℕ in atTop, StretchedExponential C (Real.sqrt d) < 1 / 2 := by
    intro C
    have h1 : Tendsto (fun d : ℕ => StretchedExponential C (Real.sqrt d)) atTop (nhds 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp sqrtTop)).const_mul C
      simpa [StretchedExponential, Function.comp_def] using this
    exact h1.eventually (gt_mem_nhds (by norm_num))
  rintro (⟨D, μ, C, _, hU, hB⟩ | ⟨D, μ, C, K, _, hK, hU, hB⟩ | ⟨D, μ, R, hU, _, hR, hk⟩)
  · refine noDecay D μ _ _ hU hB ?_
    filter_upwards [hSE C] with d hd
    exact ⟨Real.sqrt_nonneg _, hd⟩
  · refine noDecay D μ _ _ hU hB ?_
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by positivity : (0 : ℝ) < 1 / K)
    have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hSE C, hlo', eventually_ge_atTop 1] with d hd hl hd1
    refine ⟨?_, hd⟩
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd0),
      abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hl
    have := mul_le_mul_of_nonneg_left hl hK.le
    rw [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at this
    exact this
  · obtain ⟨C, _, hB⟩ := hk 1 one_pos
    refine noDecay D μ _ _ hU hB ?_
    have ht : Tendsto (fun d : ℕ => C / Real.sqrt d ^ 1) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).div_atTop sqrtTop
    filter_upwards [hR (1 / 2) (by norm_num), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with d hd hc
    refine ⟨?_, hc⟩
    rw [Real.sqrt_eq_rpow]
    exact hd
