import OMAStatements.S_mo_413695
import Mathlib

open MeasureTheory Filter Topology

private theorem sin_orth (k m : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (2 * Real.pi * (k + 1) * t) *
      Real.sin (2 * Real.pi * (m + 1) * t) = if k = m then 1 / 2 else 0 := by
  have hc : ∀ j : ℤ, ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * j * t)
      = if j = 0 then 1 else 0 := by
    intro j
    split_ifs with h
    · simp [h]
    · have h2 : 2 * Real.pi * (j : ℝ) ≠ 0 :=
        mul_ne_zero (by positivity) (Int.cast_ne_zero.2 h)
      have h3 : Real.sin (2 * Real.pi * j * 1) = 0 := by
        rw [show 2 * Real.pi * (j : ℝ) * 1 = ((2 * j : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _
      rw [intervalIntegral.integral_comp_mul_left Real.cos h2, integral_cos, h3, mul_zero,
        Real.sin_zero, sub_self, smul_zero]
  have hp : ∀ t : ℝ, Real.sin (2 * Real.pi * (k + 1) * t) * Real.sin (2 * Real.pi * (m + 1) * t)
      = (Real.cos (2 * Real.pi * (((k : ℤ) - m : ℤ) : ℝ) * t)
        - Real.cos (2 * Real.pi * (((k : ℤ) + m + 2 : ℤ) : ℝ) * t)) / 2 := by
    intro t
    push_cast
    rw [show 2 * Real.pi * ((k : ℝ) - m) * t
        = 2 * Real.pi * (k + 1) * t - 2 * Real.pi * (m + 1) * t by ring,
      show 2 * Real.pi * ((k : ℝ) + m + 2) * t
        = 2 * Real.pi * (k + 1) * t + 2 * Real.pi * (m + 1) * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [hp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, hc, hc]
  · have h3 : (k : ℤ) + m + 2 ≠ 0 := by omega
    rw [if_neg h3]
    by_cases h : k = m
    · simp [h]
    · have h4 : (k : ℤ) - m ≠ 0 := by omega
      rw [if_neg h4, if_neg h]
      simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413695.main) := by
  intro H
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let μ := volume.restrict Ω
  let ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  haveI : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hex : ∃ e : Lp ℝ 2 μ, ‖e‖ = 1 := by
    have hc := indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ))
    have h0 : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ) ≠ 0 := by
      intro h
      rw [h] at hc
      have hf : ∀ᵐ x ∂μ, False := by
        filter_upwards [hc, Lp.coeFn_zero ℝ 2 μ] with x h1 h2
        rw [h2] at h1
        simp at h1
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hf
      exact (Metric.measure_ball_pos volume _ one_pos).ne' (Measure.restrict_eq_zero.1 hf)
    exact ⟨_, norm_smul_inv_norm (𝕜 := ℝ) h0⟩
  obtain ⟨e, he⟩ := hex
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  let f : ℕ → ℝ → Lp ℝ 2 μ := fun k t =>
    (Real.sqrt 2 * Real.sin (2 * Real.pi * (k + 1) * t)) • e
  have hf : ∀ k, MemLp (f k) 2 ν := by
    intro k
    have hcont : Continuous (f k) := by
      simp only [f]
      fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt 2)
      (Eventually.of_forall fun t => ?_)
    simp only [f, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hU : ∀ k, ∃ U : Lp (Lp ℝ 2 μ) 2 ν, U =ᵐ[ν] f k := fun k => ⟨_, (hf k).coeFn_toLp⟩
  choose U hU using hU
  have hon : Orthonormal ℝ U := by
    rw [orthonormal_iff_ite]
    intro k m
    have h3 : ∫ t, inner ℝ (U k t) (U m t) ∂ν = ∫ t, 2 * (Real.sin (2 * Real.pi * (k + 1) * t)
        * Real.sin (2 * Real.pi * (m + 1) * t)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hU k, hU m] with t h4 h5
      rw [h4, h5]
      simp only [f, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      linear_combination (Real.sin (2 * Real.pi * (k + 1) * t)
        * Real.sin (2 * Real.pi * (m + 1) * t)) * h2
    rw [L2.inner_def, h3, integral_const_mul, sin_orth]
    split_ifs <;> norm_num
  have hweak : ∀ w : Lp (Lp ℝ 2 μ) 2 ν,
      Tendsto (fun k => inner ℝ (U k) w) atTop (𝓝 (inner ℝ (0 : Lp (Lp ℝ 2 μ) 2 ν) w)) := by
    intro w
    rw [inner_zero_left]
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h3 := (hon.inner_products_summable w).tendsto_atTop_zero.sqrt
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun k => Real.sqrt_sq (norm_nonneg _)
  obtain ⟨φ, _, hae⟩ := H 1 1 Ω one_pos Metric.isOpen_ball Metric.isBounded_ball U 0 hweak
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun j => 2 * (Real.sin (2 * Real.pi * (φ j + 1) * t)
      * Real.sin (2 * Real.pi * (φ j + 1) * t))) atTop (𝓝 0) := by
    filter_upwards [hae, ae_all_iff.2 hU, Lp.coeFn_zero (Lp ℝ 2 μ) 2 ν] with t h1 h3 h4
    have h5 := h1 e
    rw [h4, Pi.zero_apply, inner_zero_left] at h5
    have h6 := h5.mul h5
    rw [mul_zero] at h6
    refine h6.congr fun j => ?_
    rw [h3 (φ j)]
    simp only [f, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    linear_combination (Real.sin (2 * Real.pi * (φ j + 1) * t)
      * Real.sin (2 * Real.pi * (φ j + 1) * t)) * h2
  have hD := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun j t => 2 * (Real.sin (2 * Real.pi * (φ j + 1) * t)
      * Real.sin (2 * Real.pi * (φ j + 1) * t)))
    (f := fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))
    (fun j => (by fun_prop : Continuous fun t : ℝ => 2 * (Real.sin (2 * Real.pi * (φ j + 1) * t)
      * Real.sin (2 * Real.pi * (φ j + 1) * t))).aestronglyMeasurable)
    (integrable_const _)
    (fun j => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [Real.sin_sq_le_one (2 * Real.pi * (φ j + 1) * t),
        mul_self_nonneg (Real.sin (2 * Real.pi * (φ j + 1) * t))])
    hlim
  have h7 : ∀ j, ∫ t, 2 * (Real.sin (2 * Real.pi * (φ j + 1) * t)
      * Real.sin (2 * Real.pi * (φ j + 1) * t)) ∂ν = 1 := by
    intro j
    rw [integral_const_mul, sin_orth, if_pos rfl]
    norm_num
  simp only [h7, integral_zero] at hD
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hD)
