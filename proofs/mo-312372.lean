import OMAStatements.S_mo_312372

/-!
# Proof of Rayleigh-fading marginalization likelihood formulas (MO 312372)

We prove all four parts of the main theorem:
1. Establish the general radial-and-angular integral identity
   `∫ R > 0, R * exp (-a * R^2) * ((2π)⁻¹ * ∫ θ in 0..2π, exp (R * (b₁ cos θ + b₂ sin θ)))`
   `= (2 * a)⁻¹ * exp ((b₁^2 + b₂^2) / (4 * a))` for `a > 0`
   by converting `(-π, π)` to Cartesian `(x, y) ∈ ℝ²` via `integral_comp_polarCoord_symm`,
   splitting via `integral_prod_mul`, completing the square, and applying `integral_gaussian`.
2. Specialize `(a, b₁, b₂)` to `sgn = -1` (all `σ, σ_A > 0`) and `sgn = +1` (`N * σ_A^2 < σ^2`),
   as well as `(a, b, 0)` for the explicit radial identity.
3. Prove non-integrability for `sgn = 1` and `σ^2 ≤ N * σ_A^2` using `exp t + exp (-t) ≥ 2` on
   `[0, π]` and infinite measure of `Ici 1 ⊆ Ioi 0`.
-/

open OMA.S_mo_312372 MeasureTheory Set Real

namespace OMA.P_mo_312372

private lemma integrableOn_radial_exp_cos (a b₁ b₂ : ℝ) (ha : 0 < a) :
    IntegrableOn
      (fun p : ℝ × ℝ => p.1 * Real.exp (-a * (p.1 * Real.cos p.2) ^ 2 -
        a * (p.1 * Real.sin p.2) ^ 2 + b₁ * (p.1 * Real.cos p.2) + b₂ * (p.1 * Real.sin p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
  let B := |b₁| + |b₂| + 1
  let C := Real.exp (B ^ 2 / (2 * a))
  have hdom : IntegrableOn (fun p : ℝ × ℝ => C * Real.exp (-(a / 2) * p.1 ^ 2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have h1 : Integrable (fun r : ℝ => C * Real.exp (-(a / 2) * r ^ 2)) (volume.restrict (Ioi 0)) :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul C).integrableOn
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-π) π)) := by
      change IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) volume
      simp
    have hC : 0 ≤ C := (Real.exp_pos _).le
    change Integrable (fun p : ℝ × ℝ => C * Real.exp (-(a / 2) * p.1 ^ 2))
      ((volume.prod volume).restrict (Ioi 0 ×ˢ Ioo (-π) π))
    first | rw [Measure.prod_restrict] | rw [← Measure.prod_restrict]
    refine (MeasureTheory.integrable_prod_iff (by continuity : Continuous _).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun r => by
        simpa only [mul_one] using h2.const_mul (C * Real.exp (-(a / 2) * r ^ 2))
    · simp_rw [MeasureTheory.integral_const, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)]
      exact h1.const_mul _
  refine hdom.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_).restrict
    fun_prop
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1
    have hsc : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.cos_sq_add_sin_sq p.2
      nlinarith
    have hlin : b₁ * (p.1 * Real.cos p.2) + b₂ * (p.1 * Real.sin p.2) ≤ (|b₁| + |b₂|) * p.1 := by
      have h1 : b₁ * (p.1 * Real.cos p.2) ≤ |b₁| * p.1 := by
        calc b₁ * (p.1 * Real.cos p.2) ≤ |b₁ * (p.1 * Real.cos p.2)| := le_abs_self _
          _ = |b₁| * (p.1 * |Real.cos p.2|) := by rw [abs_mul, abs_mul, abs_of_pos hr]
          _ ≤ |b₁| * (p.1 * 1) := by
            gcongr; exact Real.abs_cos_le_one p.2
          _ = |b₁| * p.1 := by ring
      have h2 : b₂ * (p.1 * Real.sin p.2) ≤ |b₂| * p.1 := by
        calc b₂ * (p.1 * Real.sin p.2) ≤ |b₂ * (p.1 * Real.sin p.2)| := le_abs_self _
          _ = |b₂| * (p.1 * |Real.sin p.2|) := by rw [abs_mul, abs_mul, abs_of_pos hr]
          _ ≤ |b₂| * (p.1 * 1) := by
            gcongr; exact Real.abs_sin_le_one p.2
          _ = |b₂| * p.1 := by ring
      linarith
    have hr_exp : p.1 ≤ Real.exp p.1 := by linarith [Real.add_one_le_exp p.1]
    have hsq : B * p.1 - (a / 2) * p.1 ^ 2 ≤ B ^ 2 / (2 * a) := by
      have h0 : 0 ≤ (B - a * p.1) ^ 2 := sq_nonneg _
      have h1 : 2 * a * (B * p.1 - (a / 2) * p.1 ^ 2) ≤ B ^ 2 := by linarith
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hnonneg : 0 ≤ p.1 * Real.exp (-a * (p.1 * Real.cos p.2) ^ 2 -
        a * (p.1 * Real.sin p.2) ^ 2 + b₁ * (p.1 * Real.cos p.2) + b₂ * (p.1 * Real.sin p.2)) :=
      mul_nonneg hr.le (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    calc p.1 * Real.exp (-a * (p.1 * Real.cos p.2) ^ 2 -
          a * (p.1 * Real.sin p.2) ^ 2 + b₁ * (p.1 * Real.cos p.2) + b₂ * (p.1 * Real.sin p.2))
        ≤ Real.exp p.1 * Real.exp (-a * p.1 ^ 2 + (|b₁| + |b₂|) * p.1) := by
          have ha_sq : -a * (p.1 * Real.cos p.2) ^ 2 - a * (p.1 * Real.sin p.2) ^ 2 = -a * p.1 ^ 2 := by
            linear_combination -a * hsc
          exact mul_le_mul hr_exp (Real.exp_le_exp.mpr (by linarith [ha_sq, hlin]))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (B * p.1 - (a / 2) * p.1 ^ 2 - (a / 2) * p.1 ^ 2) := by
          rw [← Real.exp_add]; congr 1; simp only [B]; ring
      _ ≤ Real.exp (B ^ 2 / (2 * a) - (a / 2) * p.1 ^ 2) := by
          gcongr
      _ = C * Real.exp (-(a / 2) * p.1 ^ 2) := by
          simp only [C, sub_eq_add_neg, Real.exp_add]; ring_nf

private lemma radial_angle_linear_integral (a b₁ b₂ : ℝ) (ha : 0 < a) :
    (∫ R in Ioi (0 : ℝ), R * Real.exp (-a * R ^ 2) *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) =
      (2 * a)⁻¹ * Real.exp ((b₁ ^ 2 + b₂ ^ 2) / (4 * a)) := by
  let f : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-a * p.1 ^ 2 + b₁ * p.1) * Real.exp (-a * p.2 ^ 2 + b₂ * p.2)
  have hf_cart : ∫ p : ℝ × ℝ, f p =
      (π / a) * Real.exp ((b₁ ^ 2 + b₂ ^ 2) / (4 * a)) := by
    change ∫ p : ℝ × ℝ, Real.exp (-a * p.1 ^ 2 + b₁ * p.1) * Real.exp (-a * p.2 ^ 2 + b₂ * p.2) ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-a * x ^ 2 + b₁ * x)) (fun y : ℝ => Real.exp (-a * y ^ 2 + b₂ * y))]
    have h1d : ∀ b : ℝ, ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x) =
        Real.exp (b ^ 2 / (4 * a)) * √(π / a) := by
      intro b
      have hsq : ∀ x : ℝ, Real.exp (-a * x ^ 2 + b * x) =
          Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := by
        intro x
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      simp_rw [hsq, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun t => Real.exp (-a * t ^ 2)) (b / (2 * a)),
        integral_gaussian a]
    rw [h1d b₁, h1d b₂]
    have hsqrt : √(π / a) * √(π / a) = π / a := Real.mul_self_sqrt (by positivity)
    calc (Real.exp (b₁ ^ 2 / (4 * a)) * √(π / a)) * (Real.exp (b₂ ^ 2 / (4 * a)) * √(π / a))
        = (√(π / a) * √(π / a)) * (Real.exp (b₁ ^ 2 / (4 * a)) * Real.exp (b₂ ^ 2 / (4 * a))) := by
          ring
      _ = (π / a) * Real.exp ((b₁ ^ 2 + b₂ ^ 2) / (4 * a)) := by
          rw [hsqrt, ← Real.exp_add]; congr 2; ring
  have hpol := integral_comp_polarCoord_symm f
  rw [hf_cart, polarCoord_target] at hpol
  have hpol_eq : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • f (polarCoord.symm p) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 * Real.exp (-a * (p.1 * Real.cos p.2) ^ 2 -
          a * (p.1 * Real.sin p.2) ^ 2 + b₁ * (p.1 * Real.cos p.2) + b₂ * (p.1 * Real.sin p.2)) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p _
    dsimp only
    rw [polarCoord_symm_apply]
    simp only [smul_eq_mul, f]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpol_eq] at hpol
  have hint := integrableOn_radial_exp_cos a b₁ b₂ ha
  have hfub := MeasureTheory.setIntegral_prod _ hint
  erw [hfub] at hpol
  have hper : ∀ R : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) =
      ∫ θ in Ioo (-π) π, Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
    intro R
    let g : ℝ → ℝ := fun θ => Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))
    have hg_per : Function.Periodic g (2 * π) := fun θ => by
      simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * π), g θ = ∫ θ in (-π)..(-π + 2 * π), g θ := by
      simpa only [zero_add] using hg_per.intervalIntegral_add_eq 0 (-π)
    have hneg : (-π : ℝ) + 2 * π = π := by ring
    rw [hshift, hneg, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hrad : (∫ R in Ioi (0 : ℝ), R * Real.exp (-a * R ^ 2) *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) =
      (2 * π)⁻¹ * ∫ R in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
        R * Real.exp (-a * (R * Real.cos θ) ^ 2 -
          a * (R * Real.sin θ) ^ 2 + b₁ * (R * Real.cos θ) + b₂ * (R * Real.sin θ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro R _
    dsimp only
    rw [hper R]
    have hinner : (R * Real.exp (-a * R ^ 2)) * ((2 * π)⁻¹ *
        ∫ θ in Ioo (-π) π, Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) =
        (2 * π)⁻¹ * ∫ θ in Ioo (-π) π,
          (R * Real.exp (-a * R ^ 2)) * Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
      rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    rw [hinner]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo ?_
    intro θ _
    dsimp only
    rw [mul_assoc]
    rw [← Real.exp_add]
    congr 1; congr 1
    have hsc : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      have h := Real.cos_sq_add_sin_sq θ
      nlinarith
    linear_combination a * hsc
  rw [hrad, hpol]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma exp_cos_sin_integral_ge (R b₁ b₂ : ℝ) :
    2 * π ≤ ∫ θ in (0 : ℝ)..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
  let g : ℝ → ℝ := fun θ => Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))
  have hsplit : ∫ θ in (0 : ℝ)..(2 * π), g θ =
      (∫ θ in (0 : ℝ)..π, g θ) + ∫ θ in π..(2 * π), g θ := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hshift : ∫ θ in π..(2 * π), g θ =
      ∫ θ in (0 : ℝ)..π, Real.exp (-(R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) := by
    have h1 : ∫ θ in (0 : ℝ)..π, Real.exp (R * (b₁ * Real.cos (θ + π) + b₂ * Real.sin (θ + π))) =
        ∫ θ in (0 + π)..(π + π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) :=
      intervalIntegral.integral_comp_add_right
        (fun θ => Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) π
    rw [zero_add, show (π + π : ℝ) = 2 * π by ring] at h1
    have h2 : ∫ θ in π..(2 * π), g θ =
        ∫ θ in π..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := rfl
    rw [h2, ← h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_add_pi, Real.sin_add_pi]
    congr 1; ring
  have hadd : (∫ θ in (0 : ℝ)..π, g θ) + ∫ θ in (0 : ℝ)..π, Real.exp (-(R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) =
      ∫ θ in (0 : ℝ)..π, (g θ + Real.exp (-(R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) :=
    (intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  rw [hsplit, hshift, hadd]
  have hle : ∫ _θ in (0 : ℝ)..π, (2 : ℝ) ≤
      ∫ θ in (0 : ℝ)..π, (g θ + Real.exp (-(R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro θ _
    have h1 := Real.add_one_le_exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))
    have h2 := Real.add_one_le_exp (-(R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))
    dsimp [g]
    linarith
  simpa [intervalIntegral.integral_const, mul_comm] using hle

private lemma quadZ_polar (S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c R θ : ℝ) :
    let W := Y * Complex.exp (-Complex.I * (θ_c : ℂ))
    quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      S₀ - 2 * (R * (W.re * Real.cos θ - W.im * Real.sin θ)) + (N : ℝ) * R ^ 2 := by
  intro W
  unfold quadZ
  have hnorm : ‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = R ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I (θ : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hre : (Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-Complex.I * (θ_c : ℂ))).re =
      R * (W.re * Real.cos θ - W.im * Real.sin θ) := by
    have hmul : Y * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-Complex.I * (θ_c : ℂ)) =
        (R : ℂ) * (W * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp only [W]; ring
    rw [hmul, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring
  rw [hnorm, hre]

private lemma norm_mul_exp_neg_I (Y : ℂ) (θ_c : ℝ) :
    ‖Y * Complex.exp (-Complex.I * (θ_c : ℂ))‖ = ‖Y‖ := by
  have heq : -Complex.I * (θ_c : ℂ) = ((-θ_c : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma marginalLikelihood_eval (sgn C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ)
    (hsgn : sgn ^ 2 = 1) (hσ : 0 < σ) (hσA : 0 < σ_A)
    (ha : 0 < 1 / (2 * σ_A ^ 2) - sgn * N / (2 * σ ^ 2)) :
    let a := 1 / (2 * σ_A ^ 2) - sgn * N / (2 * σ ^ 2)
    marginalLikelihood sgn C₀ σ σ_A S₀ N Y θ_c =
      (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
        ((2 * a)⁻¹ * Real.exp ((1 / σ ^ 2 * ‖Y‖) ^ 2 / (4 * a))) := by
  intro a
  let W := Y * Complex.exp (-Complex.I * (θ_c : ℂ))
  let b₁ := -(sgn / σ ^ 2) * W.re
  let b₂ := (sgn / σ ^ 2) * W.im
  have hb_sq : b₁ ^ 2 + b₂ ^ 2 = (1 / σ ^ 2 * ‖Y‖) ^ 2 := by
    have hW : W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnormW : ‖W‖ = ‖Y‖ := norm_mul_exp_neg_I Y θ_c
    rw [hnormW] at hW
    calc b₁ ^ 2 + b₂ ^ 2 = (sgn / σ ^ 2) ^ 2 * (W.re ^ 2 + W.im ^ 2) := by
          simp only [b₁, b₂]; ring
      _ = sgn ^ 2 * (1 / σ ^ 2 * ‖Y‖) ^ 2 := by rw [hW]; ring
      _ = (1 / σ ^ 2 * ‖Y‖) ^ 2 := by rw [hsgn, one_mul]
  have hrew : (fun R : ℝ =>
      (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
            quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) =
      fun R : ℝ => (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
        (R * Real.exp (-a * R ^ 2) *
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) := by
    ext R
    have hinner : ∀ θ : ℝ,
        C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
          quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) * Real.exp (sgn * N / (2 * σ ^ 2) * R ^ 2)) *
          Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
      intro θ
      rw [quadZ_polar]
      change C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
          (S₀ - 2 * (R * (W.re * Real.cos θ - W.im * Real.sin θ)) + (N : ℝ) * R ^ 2)) = _
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      simp only [b₁, b₂]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    have hexp : Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp (sgn * N / (2 * σ ^ 2) * R ^ 2) =
        Real.exp (-a * R ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      simp only [a]
      ring
    calc (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
          ((2 * π)⁻¹ * (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) *
            Real.exp (sgn * N / (2 * σ ^ 2) * R ^ 2) *
            ∫ θ in (0 : ℝ)..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))))
        = (C₀ * Real.exp (sgn * S₀ / (2 * σ ^ 2)) / σ_A ^ 2) *
            (R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp (sgn * N / (2 * σ ^ 2) * R ^ 2)) *
              ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
                Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) := by ring
      _ = _ := by rw [hexp]
  unfold marginalLikelihood
  rw [hrew, MeasureTheory.integral_const_mul, radial_angle_linear_integral a b₁ b₂ ha, hb_sq]

private lemma not_integrableOn_diverge (C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ)
    (hσ : 0 < σ) (hσA : 0 < σ_A) (hC₀ : C₀ ≠ 0) (hle : σ ^ 2 ≤ (N : ℝ) * σ_A ^ 2) :
    ¬ IntegrableOn (fun R : ℝ =>
      (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
            quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) (Ioi 0) := by
  intro hint
  let W := Y * Complex.exp (-Complex.I * (θ_c : ℂ))
  let b₁ := -(1 / σ ^ 2) * W.re
  let b₂ := (1 / σ ^ 2) * W.im
  let c₀ := |C₀| * Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hint1 : IntegrableOn (fun _ : ℝ => c₀) (Ici (1 : ℝ)) := by
    have hsub : IntegrableOn (fun R : ℝ =>
        (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
              quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) (Ici 1) :=
      hint.mono_set (fun R (hR : 1 ≤ R) => (by linarith : (0 : ℝ) < R))
    refine MeasureTheory.Integrable.mono hsub (aestronglyMeasurable_const) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with R (hR : 1 ≤ R)
    have hinner : ∀ θ : ℝ,
        C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
          quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        (C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * Real.exp (N / (2 * σ ^ 2) * R ^ 2)) *
          Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
      intro θ
      rw [quadZ_polar]
      change C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
          (S₀ - 2 * (R * (W.re * Real.cos θ - W.im * Real.sin θ)) + (N : ℝ) * R ^ 2)) = _
      simp only [mul_assoc, ← Real.exp_add]
      congr 2; simp only [b₁, b₂]; ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    have hge_ang : 1 ≤ (2 * π)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
      have hge := exp_cos_sin_integral_ge R b₁ b₂
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      calc (1 : ℝ) = (2 * π)⁻¹ * (2 * π) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)
    have hquad_nonneg : 0 ≤ ((N : ℝ) / (2 * σ ^ 2) - 1 / (2 * σ_A ^ 2)) * R ^ 2 := by
      have hdiff : 0 ≤ (N : ℝ) / (2 * σ ^ 2) - 1 / (2 * σ_A ^ 2) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact mul_nonneg hdiff (sq_nonneg R)
    have hexp_ge : 1 ≤ Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hexp_eq : -R ^ 2 / (2 * σ_A ^ 2) + (N : ℝ) / (2 * σ ^ 2) * R ^ 2 =
          ((N : ℝ) / (2 * σ ^ 2) - 1 / (2 * σ_A ^ 2)) * R ^ 2 := by ring
      nlinarith [sq_nonneg R]
    have hval : (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
          ((2 * π)⁻¹ * (C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2) *
            ∫ θ in (0 : ℝ)..(2 * π), Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) =
        C₀ * (Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2 * R *
          (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
            Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)))) := by ring
    rw [hval, Real.norm_of_nonneg hc₀_pos.le, norm_mul, Real.norm_eq_abs]
    have hpos : 0 ≤ Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2 * R *
        (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) := by
      have h0 : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by linarith
      positivity
    rw [Real.norm_of_nonneg hpos]
    have hge_rest : 1 ≤ R *
        (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))) := by
      have h1 : 1 ≤ R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2)) :=
        one_le_mul_of_one_le_of_one_le hR hexp_ge
      exact one_le_mul_of_one_le_of_one_le h1 hge_ang
    calc c₀ = |C₀| * (Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2 * 1) := by simp only [c₀]; ring
      _ ≤ |C₀| * (Real.exp (S₀ / (2 * σ ^ 2)) / σ_A ^ 2 *
            (R * (Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) * Real.exp ((N : ℝ) / (2 * σ ^ 2) * R ^ 2)) *
              ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
                Real.exp (R * (b₁ * Real.cos θ + b₂ * Real.sin θ))))) := by
          gcongr
      _ = _ := by ring
  simp [hc₀_pos.ne', Real.volume_Ici] at hint1

end OMA.P_mo_312372

theorem OMA.solution : type_of% @OMA.S_mo_312372.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C₀ σ σ_A S₀ N Y θ_c hσ hσA
    have ha : 0 < 1 / (2 * σ_A ^ 2) - (-1 : ℝ) * N / (2 * σ ^ 2) := by
      rw [neg_mul, one_mul, neg_div, sub_neg_eq_add]; positivity
    rw [OMA.P_mo_312372.marginalLikelihood_eval (-1) C₀ σ σ_A S₀ N Y θ_c (by norm_num) hσ hσA ha]
    have hden : (N : ℝ) * σ_A ^ 2 + σ ^ 2 ≠ 0 := by positivity
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hσA0 : σ_A ≠ 0 := hσA.ne'
    have ha_eq : 1 / (2 * σ_A ^ 2) - (-1 : ℝ) * N / (2 * σ ^ 2) =
        ((N : ℝ) * σ_A ^ 2 + σ ^ 2) / (2 * σ ^ 2 * σ_A ^ 2) := by field_simp; try ring
    dsimp only; simp only [ha_eq]
    field_simp
    ring_nf
    congr 1; congr 1
    have hden4 : σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 4 + σ ^ 4 * 4 ≠ 0 := by positivity
    have hden2 : σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 2 + σ ^ 4 * 2 ≠ 0 := by positivity
    field_simp; try ring
  · intro C₀ σ σ_A S₀ N Y θ_c hσ hσA hlt
    have hpos : 0 < σ ^ 2 - (N : ℝ) * σ_A ^ 2 := sub_pos.mpr hlt
    have ha : 0 < 1 / (2 * σ_A ^ 2) - (1 : ℝ) * N / (2 * σ ^ 2) := by
      rw [one_mul, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [OMA.P_mo_312372.marginalLikelihood_eval 1 C₀ σ σ_A S₀ N Y θ_c (by norm_num) hσ hσA ha]
    have hden : σ ^ 2 - (N : ℝ) * σ_A ^ 2 ≠ 0 := hpos.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hσA0 : σ_A ≠ 0 := hσA.ne'
    have ha_eq : 1 / (2 * σ_A ^ 2) - (1 : ℝ) * N / (2 * σ ^ 2) =
        (σ ^ 2 - (N : ℝ) * σ_A ^ 2) / (2 * σ ^ 2 * σ_A ^ 2) := by field_simp; try ring
    dsimp only; simp only [ha_eq]
    field_simp
    ring_nf
    rw [mul_right_comm C₀]
    congr 1; congr 1
    have hden4 : -(σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 4) + σ ^ 4 * 4 ≠ 0 := ne_of_gt <| by
      rw [show -(σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 4) + σ ^ 4 * 4 =
        4 * σ ^ 2 * (σ ^ 2 - (N : ℝ) * σ_A ^ 2) by ring]
      positivity
    have hden2 : -(σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 2) + σ ^ 4 * 2 ≠ 0 := ne_of_gt <| by
      rw [show -(σ_A ^ 2 * σ ^ 2 * (N : ℝ) * 2) + σ ^ 4 * 2 =
        2 * σ ^ 2 * (σ ^ 2 - (N : ℝ) * σ_A ^ 2) by ring]
      positivity
    field_simp; try ring
  · exact OMA.P_mo_312372.not_integrableOn_diverge
  · intro a b ha
    have hrad := OMA.P_mo_312372.radial_angle_linear_integral a b 0 ha
    simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hrad
    refine Eq.trans ?_ hrad
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun R _ => ?_
    refine congr_arg (fun t => R * Real.exp (-a * R ^ 2) * ((2 * π)⁻¹ * t)) ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1; ring

