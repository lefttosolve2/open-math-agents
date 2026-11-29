import OMAStatements.S_mo_201596
import Mathlib

namespace WeightedPoincareCircle

open MeasureTheory

/-- Wirtinger's inequality on `[0, 2π]` for `C¹` functions with `g 0 = g (2π)` and zero mean. -/
lemma wirtinger_circle (g g' : ℝ → ℝ)
    (hper : g (2 * Real.pi) = g 0)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), g x = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (g x) ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), (g' x) ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    intro x hx
    have hu : x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := by
      rw [Set.uIcc_of_le (le_of_lt h2pi_pos)]; exact hx
    exact (hderiv x hu).continuousAt.continuousWithinAt
  set gc : ℝ → ℂ := fun x => (g x : ℂ)
  set g'c : ℝ → ℂ := fun x => (g' x : ℂ)
  have hderiv_c : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt gc (g'c x) x :=
    fun x hx => (hderiv x hx).ofReal_comp
  have hcont_c : ContinuousOn gc (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    Complex.continuous_ofReal.comp_continuousOn hcont
  have hcont'_c : ContinuousOn g'c (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    Complex.continuous_ofReal.comp_continuousOn hcont'
  have hint'_c : IntervalIntegrable g'c volume (0 : ℝ) (2 * Real.pi) :=
    hcont'_c.intervalIntegrable_of_Icc (le_of_lt h2pi_pos)
  have hmem_of_cont : ∀ (h : ℝ → ℂ), ContinuousOn h (Set.Icc (0 : ℝ) (2 * Real.pi)) →
      MemLp h 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    intro h hh
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound ?_ C ?_
    · exact (hh.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx)
  have hparseval_g := hasSum_sq_fourierCoeffOn h2pi_pos (hmem_of_cont gc hcont_c)
  have hparseval_g' := hasSum_sq_fourierCoeffOn h2pi_pos (hmem_of_cont g'c hcont'_c)
  have hterm_le : ∀ n : ℤ,
      ‖fourierCoeffOn h2pi_pos gc n‖ ^ 2 ≤ ‖fourierCoeffOn h2pi_pos g'c n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : fourierCoeffOn h2pi_pos gc 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp only [neg_zero, fourier_zero, one_smul]
        have hint : ∫ x in (0 : ℝ)..(2 * Real.pi), gc x = ((∫ x in (0 : ℝ)..(2 * Real.pi), g x : ℝ) : ℂ) :=
          intervalIntegral.integral_ofReal
        rw [hint, hmean, Complex.ofReal_zero, smul_zero]
      rw [h0, norm_zero, sq, zero_mul]
      exact sq_nonneg _
    · have hrel := fourierCoeffOn_of_hasDerivAt h2pi_pos hn hderiv_c hint'_c
      have hper_c : gc (2 * Real.pi) - gc 0 = 0 := by simp [gc, hper]
      rw [hper_c, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hrel
      have hnorm : ‖fourierCoeffOn h2pi_pos gc n‖ =
          ‖fourierCoeffOn h2pi_pos g'c n‖ / |(n : ℝ)| := by
        rw [hrel]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
        have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hsimp :
            1 / (-2 * ↑Real.pi * Complex.I * ↑n) * -(↑(2 * Real.pi) * fourierCoeffOn h2pi_pos g'c n) =
            fourierCoeffOn h2pi_pos g'c n / (Complex.I * ↑n) := by
          push_cast
          field_simp [hpi_ne, hI_ne, hn_ne]
        rw [hsimp, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      rw [hnorm]
      have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast this
      have hle : ‖fourierCoeffOn h2pi_pos g'c n‖ / |(n : ℝ)| ≤ ‖fourierCoeffOn h2pi_pos g'c n‖ :=
        div_le_self (norm_nonneg _) hn_ge1
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (abs_nonneg _)) hle 2
  have hsum_le := hasSum_le hterm_le hparseval_g hparseval_g'
  simp only [sub_zero, smul_eq_mul] at hsum_le
  have hsq_g : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖gc x‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (g x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [gc, Real.norm_eq_abs, sq_abs]
  have hsq_g' : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖g'c x‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (g' x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [g'c, Real.norm_eq_abs, sq_abs]
  rw [hsq_g, hsq_g'] at hsum_le
  exact le_of_mul_le_mul_left hsum_le (inv_pos.mpr h2pi_pos)

/-- Kernel nonnegativity: `(π - t) * sin t ≥ 0` for all `t ∈ [0, 2π]`. -/
lemma kernel_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    0 ≤ (Real.pi - t) * Real.sin t := by
  by_cases hle : t ≤ Real.pi
  · exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi ht0 hle)
  · push Not at hle
    have hsin : Real.sin t ≤ 0 := by
      have h1 : Real.sin (t - Real.pi) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hsin

/-- Main proof of the weighted Poincare inequality on the circle (`mo-201596`). -/
lemma weighted_poincare_circle
    (f φ : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f)
    (hf_pos : ∀ θ : ℝ, 0 < f θ)
    (hf_cos : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos θ) = 0)
    (hf_sin : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin θ) = 0)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hφ_orth : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * φ θ) = 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (φ θ) ^ 2) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv φ θ) ^ 2) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hf_cont : Continuous f := hf_c1.continuous
  have hφ_cont : Continuous φ := hφ_c1.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv (by norm_num)
  have hφ_hasDeriv : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ_c1.differentiable (by norm_num) x).hasDerivAt
  -- Define A(θ) = ∫_0^θ f cos, B(θ) = ∫_0^θ f sin, C0 = ∫_0^{2π} ψ f cos, D0 = ∫_0^{2π} ψ f sin
  set A : ℝ → ℝ := fun θ => ∫ ψ in (0 : ℝ)..θ, f ψ * Real.cos ψ
  set B : ℝ → ℝ := fun θ => ∫ ψ in (0 : ℝ)..θ, f ψ * Real.sin ψ
  set C0 : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), ψ * f ψ * Real.cos ψ
  set D0 : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), ψ * f ψ * Real.sin ψ
  -- Exact closed-form Green's function solution u'' + u = f!
  set u : ℝ → ℝ := fun θ =>
    Real.sin θ * A θ - Real.cos θ * B θ + (C0 / (2 * Real.pi)) * Real.sin θ -
      (D0 / (2 * Real.pi)) * Real.cos θ
  set u' : ℝ → ℝ := fun θ =>
    Real.cos θ * A θ + Real.sin θ * B θ + (C0 / (2 * Real.pi)) * Real.cos θ +
      (D0 / (2 * Real.pi)) * Real.sin θ
  have hA_deriv : ∀ θ : ℝ, HasDerivAt A (f θ * Real.cos θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mul Real.continuous_cos).intervalIntegrable 0 θ)
      ((hf_cont.mul Real.continuous_cos).stronglyMeasurableAtFilter volume (nhds θ))
      ((hf_cont.mul Real.continuous_cos).continuousAt)
  have hB_deriv : ∀ θ : ℝ, HasDerivAt B (f θ * Real.sin θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mul Real.continuous_sin).intervalIntegrable 0 θ)
      ((hf_cont.mul Real.continuous_sin).stronglyMeasurableAtFilter volume (nhds θ))
      ((hf_cont.mul Real.continuous_sin).continuousAt)
  have hu_deriv : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_sin θ).mul (hA_deriv θ)
    have h2 := (Real.hasDerivAt_cos θ).mul (hB_deriv θ)
    have h3 := (Real.hasDerivAt_sin θ).const_mul (C0 / (2 * Real.pi))
    have h4 := (Real.hasDerivAt_cos θ).const_mul (D0 / (2 * Real.pi))
    have hsum := ((h1.sub h2).add h3).sub h4
    have hval :
        Real.cos θ * A θ + Real.sin θ * (f θ * Real.cos θ) -
          (-Real.sin θ * B θ + Real.cos θ * (f θ * Real.sin θ)) +
          C0 / (2 * Real.pi) * Real.cos θ - D0 / (2 * Real.pi) * -Real.sin θ = u' θ := by
      simp only [u']; ring
    rw [hval] at hsum
    exact hsum
  have hu'_deriv : ∀ θ : ℝ, HasDerivAt u' (f θ - u θ) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_cos θ).mul (hA_deriv θ)
    have h2 := (Real.hasDerivAt_sin θ).mul (hB_deriv θ)
    have h3 := (Real.hasDerivAt_cos θ).const_mul (C0 / (2 * Real.pi))
    have h4 := (Real.hasDerivAt_sin θ).const_mul (D0 / (2 * Real.pi))
    have hsum := ((h1.add h2).add h3).add h4
    have hval :
        -Real.sin θ * A θ + Real.cos θ * (f θ * Real.cos θ) +
          (Real.cos θ * B θ + Real.sin θ * (f θ * Real.sin θ)) +
          C0 / (2 * Real.pi) * -Real.sin θ + D0 / (2 * Real.pi) * Real.cos θ = f θ - u θ := by
      simp only [u]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination f θ * hsc
    rw [hval] at hsum
    exact hsum
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_deriv x).continuousAt
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x => (hu'_deriv x).continuousAt
  -- Boundary values of u and u'
  have hA0 : A 0 = 0 := by simp [A]
  have hB0 : B 0 = 0 := by simp [B]
  have hA2pi : A (2 * Real.pi) = 0 := hf_cos
  have hB2pi : B (2 * Real.pi) = 0 := hf_sin
  have hu_per : u (2 * Real.pi) = u 0 := by
    simp [u, hA0, hB0, hA2pi, hB2pi, Real.sin_two_pi, Real.cos_two_pi]
  have hu'_per : u' (2 * Real.pi) = u' 0 := by
    simp [u', hA0, hB0, hA2pi, hB2pi, Real.sin_two_pi, Real.cos_two_pi]
  -- Nonnegativity of u on [0, 2π] via kernel representation!
  have hu_nonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ u θ := by
    intro θ hθ
    have hI1_nn : 0 ≤ ∫ ψ in (0 : ℝ)..θ, (Real.pi - (θ - ψ)) * Real.sin (θ - ψ) * f ψ := by
      refine intervalIntegral.integral_nonneg hθ.1 fun ψ hψ => ?_
      exact mul_nonneg (kernel_nonneg (by linarith [hψ.2]) (by linarith [hψ.1, hθ.2]))
        (le_of_lt (hf_pos ψ))
    have hI2_nn : 0 ≤ ∫ ψ in θ..(2 * Real.pi), (Real.pi - (ψ - θ)) * Real.sin (ψ - θ) * f ψ := by
      refine intervalIntegral.integral_nonneg hθ.2 fun ψ hψ => ?_
      exact mul_nonneg (kernel_nonneg (by linarith [hψ.1]) (by linarith [hψ.2, hθ.1]))
        (le_of_lt (hf_pos ψ))
    -- Show 2π * u(θ) = I1 + I2!
    have hfc_int : ∀ a b : ℝ, IntervalIntegrable (fun ψ => f ψ * Real.cos ψ) volume a b :=
      fun a b => (hf_cont.mul Real.continuous_cos).intervalIntegrable a b
    have hfs_int : ∀ a b : ℝ, IntervalIntegrable (fun ψ => f ψ * Real.sin ψ) volume a b :=
      fun a b => (hf_cont.mul Real.continuous_sin).intervalIntegrable a b
    have hpfc_int : ∀ a b : ℝ, IntervalIntegrable (fun ψ => ψ * f ψ * Real.cos ψ) volume a b :=
      fun a b => ((continuous_id.mul hf_cont).mul Real.continuous_cos).intervalIntegrable a b
    have hpfs_int : ∀ a b : ℝ, IntervalIntegrable (fun ψ => ψ * f ψ * Real.sin ψ) volume a b :=
      fun a b => ((continuous_id.mul hf_cont).mul Real.continuous_sin).intervalIntegrable a b
    have hI1_eq :
        (∫ ψ in (0 : ℝ)..θ, (Real.pi - (θ - ψ)) * Real.sin (θ - ψ) * f ψ) =
        (Real.pi - θ) * Real.sin θ * A θ - (Real.pi - θ) * Real.cos θ * B θ +
        Real.sin θ * (∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.cos ψ) -
        Real.cos θ * (∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.sin ψ) := by
      have hpt : ∀ ψ : ℝ, (Real.pi - (θ - ψ)) * Real.sin (θ - ψ) * f ψ =
          (((Real.pi - θ) * Real.sin θ) * (f ψ * Real.cos ψ) -
           ((Real.pi - θ) * Real.cos θ) * (f ψ * Real.sin ψ)) +
          (Real.sin θ * (ψ * f ψ * Real.cos ψ) - Real.cos θ * (ψ * f ψ * Real.sin ψ)) := by
        intro ψ; rw [Real.sin_sub]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add
            (((hfc_int 0 θ).const_mul _).sub ((hfs_int 0 θ).const_mul _))
            (((hpfc_int 0 θ).const_mul _).sub ((hpfs_int 0 θ).const_mul _)),
          intervalIntegral.integral_sub ((hfc_int 0 θ).const_mul _) ((hfs_int 0 θ).const_mul _),
          intervalIntegral.integral_sub ((hpfc_int 0 θ).const_mul _) ((hpfs_int 0 θ).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [A, B]; ring
    have hI2_eq :
        (∫ ψ in θ..(2 * Real.pi), (Real.pi - (ψ - θ)) * Real.sin (ψ - θ) * f ψ) =
        (Real.pi + θ) * Real.sin θ * A θ - (Real.pi + θ) * Real.cos θ * B θ +
        Real.sin θ * (C0 - ∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.cos ψ) -
        Real.cos θ * (D0 - ∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.sin ψ) := by
      have hpt : ∀ ψ : ℝ, (Real.pi - (ψ - θ)) * Real.sin (ψ - θ) * f ψ =
          (((Real.pi + θ) * Real.cos θ) * (f ψ * Real.sin ψ) -
           ((Real.pi + θ) * Real.sin θ) * (f ψ * Real.cos ψ)) +
          (Real.sin θ * (ψ * f ψ * Real.cos ψ) - Real.cos θ * (ψ * f ψ * Real.sin ψ)) := by
        intro ψ; rw [Real.sin_sub]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add
            (((hfs_int θ (2 * Real.pi)).const_mul _).sub ((hfc_int θ (2 * Real.pi)).const_mul _))
            (((hpfc_int θ (2 * Real.pi)).const_mul _).sub ((hpfs_int θ (2 * Real.pi)).const_mul _)),
          intervalIntegral.integral_sub ((hfs_int θ (2 * Real.pi)).const_mul _)
            ((hfc_int θ (2 * Real.pi)).const_mul _),
          intervalIntegral.integral_sub ((hpfc_int θ (2 * Real.pi)).const_mul _)
            ((hpfs_int θ (2 * Real.pi)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hA_tail : ∫ ψ in θ..(2 * Real.pi), f ψ * Real.cos ψ = -A θ := by
        have h := intervalIntegral.integral_add_adjacent_intervals (hfc_int 0 θ) (hfc_int θ (2 * Real.pi))
        linarith [hf_cos]
      have hB_tail : ∫ ψ in θ..(2 * Real.pi), f ψ * Real.sin ψ = -B θ := by
        have h := intervalIntegral.integral_add_adjacent_intervals (hfs_int 0 θ) (hfs_int θ (2 * Real.pi))
        linarith [hf_sin]
      have hC_tail : ∫ ψ in θ..(2 * Real.pi), ψ * f ψ * Real.cos ψ =
          C0 - ∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.cos ψ := by
        have h := intervalIntegral.integral_add_adjacent_intervals (hpfc_int 0 θ) (hpfc_int θ (2 * Real.pi))
        linarith
      have hD_tail : ∫ ψ in θ..(2 * Real.pi), ψ * f ψ * Real.sin ψ =
          D0 - ∫ ψ in (0 : ℝ)..θ, ψ * f ψ * Real.sin ψ := by
        have h := intervalIntegral.integral_add_adjacent_intervals (hpfs_int 0 θ) (hpfs_int θ (2 * Real.pi))
        linarith
      rw [hA_tail, hB_tail, hC_tail, hD_tail]; ring
    have h2pi_u : 2 * Real.pi * u θ =
        (∫ ψ in (0 : ℝ)..θ, (Real.pi - (θ - ψ)) * Real.sin (θ - ψ) * f ψ) +
        (∫ ψ in θ..(2 * Real.pi), (Real.pi - (ψ - θ)) * Real.sin (ψ - θ) * f ψ) := by
      rw [hI1_eq, hI2_eq]
      simp only [u]
      have hne : (2 * Real.pi) ≠ 0 := ne_of_gt h2pi_pos
      field_simp [hne]
      ring
    nlinarith
  -- Integration by parts identity for u: ∫ (u' * h' - u * h) = - ∫ f * h whenever h(2π) = h(0)
  have hIBP : ∀ (h h' : ℝ → ℝ),
      h (2 * Real.pi) = h 0 →
      (∀ x : ℝ, HasDerivAt h (h' x) x) →
      Continuous h' →
      (∫ x in (0 : ℝ)..(2 * Real.pi), (u' x * h' x - u x * h x)) =
        - ∫ x in (0 : ℝ)..(2 * Real.pi), f x * h x := by
    intro h h' hh_per hh_deriv hh'_cont
    have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun x _ => hu'_deriv x) (fun x _ => hh_deriv x)
      ((hf_cont.sub hu_cont).intervalIntegrable 0 (2 * Real.pi))
      (hh'_cont.intervalIntegrable 0 (2 * Real.pi))
    rw [hu'_per, hh_per, sub_self, zero_sub] at hparts
    have hint1 : IntervalIntegrable (fun x => u' x * h' x) volume (0 : ℝ) (2 * Real.pi) :=
      (hu'_cont.mul hh'_cont).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun x => u x * h x) volume (0 : ℝ) (2 * Real.pi) :=
      (hu_cont.mul hh_cont).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub hint1 hint2, hparts]
    have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), (f x - u x) * h x) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), f x * h x) - ∫ x in (0 : ℝ)..(2 * Real.pi), u x * h x := by
      have hpt : ∀ x, (f x - u x) * h x = f x * h x - u x * h x := fun x => by ring
      simp_rw [hpt]
      have hint3 : IntervalIntegrable (fun x => f x * h x) volume (0 : ℝ) (2 * Real.pi) :=
        (hf_cont.mul hh_cont).intervalIntegrable 0 (2 * Real.pi)
      exact intervalIntegral.integral_sub hint3 hint2
    rw [hsplit]; ring
  -- Mean M of f (= mean of u since ∫ u'' = 0!)
  set M : ℝ := (∫ x in (0 : ℝ)..(2 * Real.pi), f x) / (2 * Real.pi)
  have hM_pos : 0 < M := by
    refine div_pos ?_ h2pi_pos
    exact intervalIntegral.integral_pos h2pi_pos hf_cont.continuousOn
      (fun x _ => le_of_lt (hf_pos x)) ⟨0, ⟨le_refl 0, le_of_lt h2pi_pos⟩, hf_pos 0⟩
  have hu_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), u x = 2 * Real.pi * M := by
    have h1 := hIBP (fun _ => 1) (fun _ => 0) rfl (fun _ => hasDerivAt_const _ _) continuous_const
    simp only [mul_zero, zero_sub, mul_one, intervalIntegral.integral_neg] at h1
    have hf_int : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 2 * Real.pi * M := by
      simp only [M]; field_simp [ne_of_gt h2pi_pos]
    linarith
  -- Mean c of φ, and mean-zero shifts ψ = φ - c, u0 = u - M
  set c : ℝ := (∫ x in (0 : ℝ)..(2 * Real.pi), φ x) / (2 * Real.pi)
  set ψ : ℝ → ℝ := fun x => φ x - c
  set u0 : ℝ → ℝ := fun x => u x - M
  have hψ_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), ψ x = 0 := by
    simp only [ψ]
    rw [intervalIntegral.integral_sub (hφ_cont.intervalIntegrable 0 (2 * Real.pi))
          (intervalIntegrable_const),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [c]; field_simp [ne_of_gt h2pi_pos]; ring
  have hu0_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), u0 x = 0 := by
    simp only [u0]
    rw [intervalIntegral.integral_sub (hu_cont.intervalIntegrable 0 (2 * Real.pi))
          (intervalIntegrable_const),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, hu_mean, sub_self]
  -- Define quadratic form B_form(g, h) = ∫ (g' h' - g h)
  -- For any t : ℝ, g_t = u0 + t • ψ has zero mean and g_t(2π) = g_t(0), so by Wirtinger B(g_t, g_t) ≥ 0!
  set Q_u0 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (u' x ^ 2 - u0 x ^ 2)
  set Q_ψ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ x ^ 2 - ψ x ^ 2)
  set B_cross : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), (u' x * deriv φ x - u0 x * ψ x)
  have hquad_nonneg : ∀ t : ℝ, 0 ≤ Q_u0 + 2 * t * B_cross + t ^ 2 * Q_ψ := by
    intro t
    set g : ℝ → ℝ := fun x => u0 x + t * ψ x
    set g' : ℝ → ℝ := fun x => u' x + t * deriv φ x
    have hg_per : g (2 * Real.pi) = g 0 := by
      have hφ2 : φ (2 * Real.pi) = φ 0 := by simpa using hφ_per 0
      simp [g, u0, ψ, hu_per, hφ2]
    have hg_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' x) x := by
      intro x _
      have h1 : HasDerivAt u0 (u' x) x := (hu_deriv x).sub_const M
      have h2 : HasDerivAt ψ (deriv φ x) x := (hφ_hasDeriv x).sub_const c
      exact h1.add (h2.const_mul t)
    have hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (hu'_cont.add (continuous_const.mul hφ'_cont)).continuousOn
    have hg_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), g x = 0 := by
      simp only [g]
      have hi_u0 : IntervalIntegrable u0 volume (0 : ℝ) (2 * Real.pi) :=
        (hu_cont.sub continuous_const).intervalIntegrable 0 (2 * Real.pi)
      have hi_ψ : IntervalIntegrable ψ volume (0 : ℝ) (2 * Real.pi) :=
        (hφ_cont.sub continuous_const).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add hi_u0 (hi_ψ.const_mul t),
          intervalIntegral.integral_const_mul, hu0_mean, hψ_mean, mul_zero, add_zero]
    have hw := wirtinger_circle g g' hg_per hg_deriv hg'_cont hg_mean
    have hexpand :
        (∫ x in (0 : ℝ)..(2 * Real.pi), (g' x) ^ 2) - (∫ x in (0 : ℝ)..(2 * Real.pi), (g x) ^ 2) =
        Q_u0 + 2 * t * B_cross + t ^ 2 * Q_ψ := by
      have hint_g' : IntervalIntegrable (fun x => (g' x) ^ 2) volume 0 (2 * Real.pi) :=
        ((hu'_cont.add (continuous_const.mul hφ'_cont)).pow 2).intervalIntegrable 0 (2 * Real.pi)
      have hint_g : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 (2 * Real.pi) :=
        (((hu_cont.sub continuous_const).add
          (continuous_const.mul (hφ_cont.sub continuous_const))).pow 2).intervalIntegrable 0 (2 * Real.pi)
      rw [← intervalIntegral.integral_sub hint_g' hint_g]
      have hpt : ∀ x : ℝ, (g' x) ^ 2 - (g x) ^ 2 =
          (u' x ^ 2 - u0 x ^ 2) + (2 * t) * (u' x * deriv φ x - u0 x * ψ x) +
            (t ^ 2) * (deriv φ x ^ 2 - ψ x ^ 2) := by
        intro x; simp only [g, g']; ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun x => u' x ^ 2 - u0 x ^ 2) volume 0 (2 * Real.pi) :=
        ((hu'_cont.pow 2).sub ((hu_cont.sub continuous_const).pow 2)).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun x => u' x * deriv φ x - u0 x * ψ x) volume 0 (2 * Real.pi) :=
        ((hu'_cont.mul hφ'_cont).sub
          ((hu_cont.sub continuous_const).mul (hφ_cont.sub continuous_const))).intervalIntegrable 0 (2 * Real.pi)
      have hi3 : IntervalIntegrable (fun x => deriv φ x ^ 2 - ψ x ^ 2) volume 0 (2 * Real.pi) :=
        ((hφ'_cont.pow 2).sub ((hφ_cont.sub continuous_const).pow 2)).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (hi1.add (hi2.const_mul _)) (hi3.const_mul _),
          intervalIntegral.integral_add hi1 (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hQψ_nn : 0 ≤ Q_ψ := by
    have hψ_per : ψ (2 * Real.pi) = ψ 0 := by
      have hφ2 : φ (2 * Real.pi) = φ 0 := by simpa using hφ_per 0
      simp [ψ, hφ2]
    have hw := wirtinger_circle ψ (deriv φ) hψ_per
      (fun x _ => (hφ_hasDeriv x).sub_const c) hφ'_cont.continuousOn hψ_mean
    have hi_d : IntervalIntegrable (fun x => (deriv φ x) ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
      (hφ'_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hi_ψ2 : IntervalIntegrable (fun x => (ψ x) ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
      ((hφ_cont.sub continuous_const).pow 2).intervalIntegrable 0 (2 * Real.pi)
    simp only [Q_ψ]
    rw [intervalIntegral.integral_sub hi_d hi_ψ2]
    linarith
  -- Discriminant gives B_cross ^ 2 ≤ Q_u0 * Q_ψ!
  have hCS : B_cross ^ 2 ≤ Q_u0 * Q_ψ := by
    by_cases hQψ0 : Q_ψ = 0
    · rw [hQψ0, mul_zero]
      have hB0 : B_cross = 0 := by
        by_contra hne
        have h := hquad_nonneg (-(Q_u0 + 1) / (2 * B_cross))
        rw [hQψ0, mul_zero, add_zero] at h
        have : 2 * (-(Q_u0 + 1) / (2 * B_cross)) * B_cross = -(Q_u0 + 1) := by
          field_simp [hne]
        linarith
      rw [hB0]; norm_num
    · have hQψ_pos : 0 < Q_ψ := lt_of_le_of_ne hQψ_nn (Ne.symm hQψ0)
      have h := hquad_nonneg (-B_cross / Q_ψ)
      have heq : Q_u0 + 2 * (-B_cross / Q_ψ) * B_cross + (-B_cross / Q_ψ) ^ 2 * Q_ψ =
          (Q_u0 * Q_ψ - B_cross ^ 2) / Q_ψ := by
        field_simp [ne_of_gt hQψ_pos]; ring
      rw [heq, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  -- Compute B_cross = 2π M c!
  have hB_cross_eq : B_cross = 2 * Real.pi * M * c := by
    have hψ_per : ψ (2 * Real.pi) = ψ 0 := by
      have hφ2 : φ (2 * Real.pi) = φ 0 := by simpa using hφ_per 0
      simp [ψ, hφ2]
    have hibp := hIBP ψ (deriv φ) hψ_per (fun x => (hφ_hasDeriv x).sub_const c) hφ'_cont
    have hB_rew : B_cross = ∫ x in (0 : ℝ)..(2 * Real.pi), (u' x * deriv φ x - u x * ψ x) := by
      simp only [B_cross, u0]
      have hpt : ∀ x, u' x * deriv φ x - (u x - M) * ψ x =
          (u' x * deriv φ x - u x * ψ x) + M * ψ x := fun x => by ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun x => u' x * deriv φ x - u x * ψ x) volume (0 : ℝ) (2 * Real.pi) :=
        ((hu'_cont.mul hφ'_cont).sub (hu_cont.mul (hφ_cont.sub continuous_const))).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun x => M * ψ x) volume (0 : ℝ) (2 * Real.pi) :=
        ((hφ_cont.sub continuous_const).intervalIntegrable 0 (2 * Real.pi)).const_mul M
      rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, hψ_mean, mul_zero, add_zero]
    rw [hB_rew, hibp]
    have hfψ : ∫ x in (0 : ℝ)..(2 * Real.pi), f x * ψ x = - (2 * Real.pi * M * c) := by
      simp only [ψ]
      have hpt : ∀ x, f x * (φ x - c) = f x * φ x - c * f x := fun x => by ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun x => f x * φ x) volume (0 : ℝ) (2 * Real.pi) :=
        (hf_cont.mul hφ_cont).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun x => c * f x) volume (0 : ℝ) (2 * Real.pi) :=
        (hf_cont.intervalIntegrable 0 (2 * Real.pi)).const_mul c
      rw [intervalIntegral.integral_sub hi1 hi2,
          hφ_orth, intervalIntegral.integral_const_mul, zero_sub]
      have hf_int : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 2 * Real.pi * M := by
        simp only [M]; field_simp [ne_of_gt h2pi_pos]
      rw [hf_int]; ring
    rw [hfψ, neg_neg]
  -- Compute Q_u0 ≤ 2π M^2!
  have hQ_u0_le : Q_u0 ≤ 2 * Real.pi * M ^ 2 := by
    have hibp := hIBP u u' hu_per hu_deriv hu'_cont
    have huf_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), f x * u x := by
      refine intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun x hx => ?_
      exact mul_nonneg (le_of_lt (hf_pos x)) (hu_nonneg x hx)
    have hQu0_eq : Q_u0 = (∫ x in (0 : ℝ)..(2 * Real.pi), (u' x * u' x - u x * u x)) +
        2 * Real.pi * M ^ 2 := by
      simp only [Q_u0, u0]
      have hpt : ∀ x, u' x ^ 2 - (u x - M) ^ 2 =
          (u' x * u' x - u x * u x) + (2 * M * u x - M ^ 2) := fun x => by ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun x => u' x * u' x - u x * u x) volume (0 : ℝ) (2 * Real.pi) :=
        ((hu'_cont.mul hu'_cont).sub (hu_cont.mul hu_cont)).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun x => 2 * M * u x) volume (0 : ℝ) (2 * Real.pi) :=
        (hu_cont.intervalIntegrable 0 (2 * Real.pi)).const_mul (2 * M)
      have hi3 : IntervalIntegrable (fun _ : ℝ => M ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add hi1 (hi2.sub hi3),
          intervalIntegral.integral_sub hi2 hi3,
          intervalIntegral.integral_const_mul, hu_mean, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
      ring
    linarith
  -- Relate Q_ψ to ∫ (deriv φ)^2 - ∫ φ^2!
  have hQ_ψ_eq : Q_ψ = (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ x) ^ 2) -
      (∫ x in (0 : ℝ)..(2 * Real.pi), (φ x) ^ 2) + 2 * Real.pi * c ^ 2 := by
    simp only [Q_ψ, ψ]
    have hpt : ∀ x, deriv φ x ^ 2 - (φ x - c) ^ 2 =
        (deriv φ x ^ 2 - φ x ^ 2) + (2 * c * φ x - c ^ 2) := fun x => by ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun x => (deriv φ x) ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
      (hφ'_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun x => (φ x) ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
      (hφ_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hi3 : IntervalIntegrable (fun x => 2 * c * φ x) volume (0 : ℝ) (2 * Real.pi) :=
      (hφ_cont.intervalIntegrable 0 (2 * Real.pi)).const_mul (2 * c)
    have hi4 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.sub hi2) (hi3.sub hi4),
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_sub hi3 hi4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have hφ_int : ∫ x in (0 : ℝ)..(2 * Real.pi), φ x = 2 * Real.pi * c := by
      simp only [c]; field_simp [ne_of_gt h2pi_pos]
    rw [hφ_int]; ring
  -- Combine B_cross^2 ≤ Q_u0 * Q_ψ with B_cross = 2π M c and Q_u0 ≤ 2π M^2!
  have hfinal : (2 * Real.pi * M * c) ^ 2 ≤ (2 * Real.pi * M ^ 2) * Q_ψ := by
    rw [← hB_cross_eq]
    exact le_trans hCS (mul_le_mul_of_nonneg_right hQ_u0_le hQψ_nn)
  have h2piM_pos : 0 < 2 * Real.pi * M ^ 2 := by positivity
  have h2pic : 2 * Real.pi * c ^ 2 ≤ Q_ψ := by
    have : (2 * Real.pi * M ^ 2) * (2 * Real.pi * c ^ 2) ≤ (2 * Real.pi * M ^ 2) * Q_ψ := by
      linarith [show (2 * Real.pi * M * c) ^ 2 = (2 * Real.pi * M ^ 2) * (2 * Real.pi * c ^ 2) by ring]
    exact le_of_mul_le_mul_left this h2piM_pos
  linarith

end WeightedPoincareCircle

theorem OMA.solution : type_of% @OMA.S_mo_201596.main := by
  intro f φ hf_c1 _hf_per hf_pos hf_cos hf_sin hφ_c1 hφ_per hφ_orth
  exact WeightedPoincareCircle.weighted_poincare_circle f φ hf_c1 hf_pos hf_cos hf_sin hφ_c1 hφ_per hφ_orth
