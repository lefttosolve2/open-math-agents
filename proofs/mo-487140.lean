import OMAStatements.S_mo_487140

namespace OMA.S_mo_487140_proof

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

/-!
Piecewise-linear ramp function and its derivative
-/

noncomputable def ramp (ε : ℝ) (x : ℝ) : ℝ :=
  max 0 (min (x / ε) (min 1 (2 - x)))

noncomputable def rampDeriv (ε : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 ε) (fun _ => 1 / ε) x +
  Set.indicator (Set.Ioc 1 2) (fun _ => (-1 : ℝ)) x

private lemma ramp_nonneg (ε x : ℝ) : 0 ≤ ramp ε x :=
  le_max_left _ _

private lemma ramp_le_one (ε x : ℝ) : ramp ε x ≤ 1 :=
  max_le zero_le_one ((min_le_right _ _).trans (min_le_left _ _))

private lemma ramp_continuous (ε : ℝ) : Continuous (ramp ε) := by
  unfold ramp
  fun_prop

private lemma ramp_eq_zero_of_le_zero {ε x : ℝ} (hε0 : 0 < ε) (hx : x ≤ 0) : ramp ε x = 0 := by
  unfold ramp
  have h1 : x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hε0.le
  exact max_eq_left ((min_le_left _ _).trans h1)

private lemma ramp_eq_zero_of_two_le {ε x : ℝ} (hx : 2 ≤ x) : ramp ε x = 0 := by
  unfold ramp
  have h1 : 2 - x ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h1))

private lemma ramp_eq_on_Icc_zero_eps {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hx0 : 0 ≤ x) (hxε : x ≤ ε) : ramp ε x = x / ε := by
  unfold ramp
  have hdiv0 : 0 ≤ x / ε := div_nonneg hx0 hε0.le
  have hdiv1 : x / ε ≤ 1 := (div_le_one hε0).2 hxε
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - x), min_eq_left hdiv1, max_eq_right hdiv0]

private lemma ramp_eq_on_Icc_eps_one {ε x : ℝ} (hε0 : 0 < ε)
    (hxε : ε ≤ x) (hx1 : x ≤ 1) : ramp ε x = 1 := by
  unfold ramp
  have hdiv1 : 1 ≤ x / ε := (one_le_div hε0).2 hxε
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - x), min_eq_right hdiv1, max_eq_right zero_le_one]

private lemma ramp_eq_on_Icc_one_two {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : ramp ε x = 2 - x := by
  unfold ramp
  have hdiv1 : 1 ≤ x / ε := (one_le_div hε0).2 (by linarith)
  rw [min_eq_right (by linarith : 2 - x ≤ 1),
      min_eq_right (by linarith : 2 - x ≤ x / ε),
      max_eq_right (by linarith : (0 : ℝ) ≤ 2 - x)]

private lemma ramp_eq_indicator {ε : ℝ} (hε0 : 0 < ε) :
    ramp ε = Set.indicator (Set.Icc 0 2) (ramp ε) := by
  ext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact ramp_eq_zero_of_le_zero hε0 hx.le
    · exact ramp_eq_zero_of_two_le hx.le

private lemma ramp_integrable {ε : ℝ} (hε0 : 0 < ε) : Integrable (ramp ε) := by
  rw [ramp_eq_indicator hε0, integrable_indicator_iff measurableSet_Icc]
  exact (ramp_continuous ε).continuousOn.integrableOn_Icc

private lemma integral_norm_ramp_le {ε : ℝ} (hε0 : 0 < ε) :
    ∫ x : ℝ, ‖ramp ε x‖ ≤ 2 := by
  have hcompl : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 2 → ‖ramp ε x‖ = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · simp [ramp_eq_zero_of_le_zero hε0 hx.le]
    · simp [ramp_eq_zero_of_two_le hx.le]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hle : ∫ x in Set.Icc (0 : ℝ) 2, ‖ramp ε x‖ ≤ ∫ _ in Set.Icc (0 : ℝ) 2, (1 : ℝ) := by
    refine setIntegral_mono_on (ramp_integrable hε0).norm.integrableOn (integrable_const 1)
      measurableSet_Icc fun x _ => ?_
    rw [Real.norm_of_nonneg (ramp_nonneg ε x)]
    exact ramp_le_one ε x
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma indicator_Ioc_integrable (u v c : ℝ) :
    Integrable (Set.indicator (Set.Ioc u v) (fun _ => c)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrable_const c

private lemma rampDeriv_integrable (ε : ℝ) : Integrable (rampDeriv ε) :=
  (indicator_Ioc_integrable 0 ε (1 / ε)).fun_add (indicator_Ioc_integrable 1 2 (-1))

private lemma integral_norm_indicator_Ioc {u v c : ℝ} (huv : u ≤ v) :
    ∫ x : ℝ, ‖Set.indicator (Set.Ioc u v) (fun _ => c) x‖ = (v - u) * |c| := by
  have h : (fun x : ℝ => ‖Set.indicator (Set.Ioc u v) (fun _ => c) x‖) =
      Set.indicator (Set.Ioc u v) (fun _ => ‖c‖) := by
    ext x
    by_cases hx : x ∈ Set.Ioc u v <;> simp [hx]
  rw [h, integral_indicator_const ‖c‖ measurableSet_Ioc, smul_eq_mul,
      Real.volume_real_Ioc_of_le huv, Real.norm_eq_abs]

private lemma integral_norm_rampDeriv_le {ε : ℝ} (hε0 : 0 < ε) :
    ∫ x : ℝ, ‖rampDeriv ε x‖ ≤ 2 := by
  have hint1 : Integrable (fun x : ℝ => ‖Set.indicator (Set.Ioc 0 ε) (fun _ => 1 / ε) x‖) :=
    (indicator_Ioc_integrable 0 ε (1 / ε)).norm
  have hint2 : Integrable (fun x : ℝ => ‖Set.indicator (Set.Ioc 1 2) (fun _ => (-1 : ℝ)) x‖) :=
    (indicator_Ioc_integrable 1 2 (-1)).norm
  calc
    ∫ x : ℝ, ‖rampDeriv ε x‖
      ≤ ∫ x : ℝ, (‖Set.indicator (Set.Ioc 0 ε) (fun _ => 1 / ε) x‖ +
          ‖Set.indicator (Set.Ioc 1 2) (fun _ => (-1 : ℝ)) x‖) :=
        integral_mono (rampDeriv_integrable ε).norm (hint1.fun_add hint2)
          (fun x => norm_add_le _ _)
    _ = (∫ x : ℝ, ‖Set.indicator (Set.Ioc 0 ε) (fun _ => 1 / ε) x‖) +
          (∫ x : ℝ, ‖Set.indicator (Set.Ioc 1 2) (fun _ => (-1 : ℝ)) x‖) :=
        integral_add hint1 hint2
    _ = (ε - 0) * |1 / ε| + (2 - 1) * |(-1 : ℝ)| := by
        rw [integral_norm_indicator_Ioc hε0.le,
            integral_norm_indicator_Ioc (by norm_num : (1 : ℝ) ≤ 2)]
    _ = 2 := by
        rw [abs_of_pos (one_div_pos.2 hε0), abs_neg, abs_one]
        have hε : ε * (1 / ε) = 1 := by rw [one_div]; exact mul_inv_cancel₀ hε0.ne'
        linarith

private lemma intervalIntegral_indicator_Ioc_of_le {u v c a b : ℝ} (huv : u ≤ v) (hab : a ≤ b) :
    ∫ t in a..b, Set.indicator (Set.Ioc u v) (fun _ => c) t =
      c * (min (max b u) v - min (max a u) v) := by
  have hinter : Set.Ioc a b ∩ Set.Ioc u v = Set.Ioc (max a u) (min b v) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
      hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
  have hlen : max (min b v - max a u) 0 = min (max b u) v - min (max a u) v := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [hlen, mul_comm]

private lemma intervalIntegral_indicator_Ioc {u v c : ℝ} (huv : u ≤ v) (a b : ℝ) :
    ∫ t in a..b, Set.indicator (Set.Ioc u v) (fun _ => c) t =
      c * (min (max b u) v - min (max a u) v) := by
  rcases le_total a b with hab | hba
  · exact intervalIntegral_indicator_Ioc_of_le huv hab
  · rw [intervalIntegral.integral_symm, intervalIntegral_indicator_Ioc_of_le huv hba]
    ring

private lemma ramp_eq_primitives {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ) :
    ramp ε x = (1 / ε) * min (max x 0) ε + (-1 : ℝ) * (min (max x 1) 2 - 1) := by
  have hεmul : (1 / ε) * ε = 1 := by rw [one_div]; exact inv_mul_cancel₀ hε0.ne'
  rcases le_total x 0 with hx0 | hx0
  · rw [ramp_eq_zero_of_le_zero hε0 hx0, max_eq_right hx0, min_eq_left hε0.le,
        max_eq_right (by linarith : x ≤ 1), min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
    ring
  · rcases le_total x ε with hxε | hxε
    · rw [ramp_eq_on_Icc_zero_eps hε0 hε1 hx0 hxε, max_eq_left hx0, min_eq_left hxε,
          max_eq_right (by linarith : x ≤ 1), min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
      ring
    · rcases le_total x 1 with hx1 | hx1
      · rw [ramp_eq_on_Icc_eps_one hε0 hxε hx1, max_eq_left hx0, min_eq_right hxε,
            max_eq_right hx1, min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
        linarith
      · rcases le_total x 2 with hx2 | hx2
        · rw [ramp_eq_on_Icc_one_two hε0 hε1 hx1 hx2, max_eq_left hx0,
              min_eq_right (by linarith : ε ≤ x), max_eq_left hx1, min_eq_left hx2]
          linarith
        · rw [ramp_eq_zero_of_two_le hx2, max_eq_left hx0,
              min_eq_right (by linarith : ε ≤ x),
              max_eq_left (by linarith : (1 : ℝ) ≤ x), min_eq_right hx2]
          linarith

private lemma ramp_ftc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (a b : ℝ) :
    ramp ε b - ramp ε a = ∫ t in a..b, rampDeriv ε t := by
  unfold rampDeriv
  rw [intervalIntegral.integral_add
        (indicator_Ioc_integrable 0 ε (1 / ε)).intervalIntegrable
        (indicator_Ioc_integrable 1 2 (-1)).intervalIntegrable,
      intervalIntegral_indicator_Ioc hε0.le a b,
      intervalIntegral_indicator_Ioc (by norm_num : (1 : ℝ) ≤ 2) a b,
      ramp_eq_primitives hε0 hε1 b, ramp_eq_primitives hε0 hε1 a]
  ring

/-!
Exact sine integral and imaginary part of the Fourier transform of ramp
-/

private lemma integrable_fourierIntegrand {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have h1 : AEStronglyMeasurable (fun x : ℝ => (f x : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) volume :=
      (by fun_prop : Continuous
        (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)))).aestronglyMeasurable
    exact h1.fun_mul h2
  · have harg : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private lemma fourierTransformR_im {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    (OMA.S_mo_487140.fourierTransformR f ξ).im = - ∫ x : ℝ, f x * Real.sin (ξ * x) := by
  unfold OMA.S_mo_487140.fourierTransformR
  have him := (Complex.imCLM.integral_comp_comm (integrable_fourierIntegrand hf ξ)).symm
  simp only [Complex.imCLM_apply] at him
  rw [him, ← integral_neg]
  congr 1
  ext x
  have harg : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

private lemma integral_piece1 {ε ξ : ℝ} (hε0 : 0 < ε) (hξ : ξ ≠ 0) :
    ∫ x in (0 : ℝ)..ε, (x / ε) * Real.sin (ξ * x) =
      -Real.cos (ξ * ε) / ξ + Real.sin (ξ * ε) / (ε * ξ ^ 2) := by
  let F : ℝ → ℝ := fun x => -(x * Real.cos (ξ * x)) / (ε * ξ) + Real.sin (ξ * x) / (ε * ξ ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((x / ε) * Real.sin (ξ * x)) x := by
    intro x
    have hξx : HasDerivAt (fun t : ℝ => ξ * t) ξ x := hasDerivAt_const_mul ξ
    have h1 : HasDerivAt (fun t : ℝ => -(t * Real.cos (ξ * t)) / (ε * ξ))
        (-(1 * Real.cos (ξ * x) + x * (-Real.sin (ξ * x) * ξ)) / (ε * ξ)) x :=
      (((hasDerivAt_id' x).fun_mul hξx.cos).fun_neg).div_const (ε * ξ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (ξ * t) / (ε * ξ ^ 2))
        (Real.cos (ξ * x) * ξ / (ε * ξ ^ 2)) x :=
      hξx.sin.div_const (ε * ξ ^ 2)
    have hval : -(1 * Real.cos (ξ * x) + x * (-Real.sin (ξ * x) * ξ)) / (ε * ξ) +
        Real.cos (ξ * x) * ξ / (ε * ξ ^ 2) = (x / ε) * Real.sin (ξ * x) := by
      have hε : ε ≠ 0 := hε0.ne'
      field_simp [hε, hξ]
      ring
    simpa only [hval] using h1.fun_add h2
  have hcont : Continuous (fun x : ℝ => (x / ε) * Real.sin (ξ * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable 0 ε)]
  dsimp only [F]
  simp only [mul_zero, zero_mul, Real.sin_zero, neg_zero, zero_div, add_zero, sub_zero]
  field [hε0.ne', hξ]

private lemma integral_piece2 {ε ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in ε..(1 : ℝ), (1 : ℝ) * Real.sin (ξ * x) =
      -Real.cos ξ / ξ + Real.cos (ξ * ε) / ξ := by
  let F : ℝ → ℝ := fun x => -Real.cos (ξ * x) / ξ
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1 : ℝ) * Real.sin (ξ * x)) x := by
    intro x
    have hξx : HasDerivAt (fun t : ℝ => ξ * t) ξ x := hasDerivAt_const_mul ξ
    have hval : -(-Real.sin (ξ * x) * ξ) / ξ = (1 : ℝ) * Real.sin (ξ * x) := by
      field_simp [hξ]
    simpa only [hval] using (hξx.cos.fun_neg).div_const ξ
  have hcont : Continuous (fun x : ℝ => (1 : ℝ) * Real.sin (ξ * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable ε 1)]
  dsimp only [F]
  rw [mul_one]
  ring

private lemma integral_piece3 {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (1 : ℝ)..2, (2 - x) * Real.sin (ξ * x) =
      Real.cos ξ / ξ - (Real.sin (2 * ξ) - Real.sin ξ) / ξ ^ 2 := by
  let F : ℝ → ℝ := fun x => -((2 - x) * Real.cos (ξ * x)) / ξ - Real.sin (ξ * x) / ξ ^ 2
  have hderiv : ∀ x : ℝ, HasDerivAt F ((2 - x) * Real.sin (ξ * x)) x := by
    intro x
    have hξx : HasDerivAt (fun t : ℝ => ξ * t) ξ x := hasDerivAt_const_mul ξ
    have h2x : HasDerivAt (fun t : ℝ => (2 : ℝ) - t) (-1) x :=
      HasDerivAt.const_sub (2 : ℝ) (hasDerivAt_id' x)
    have h1 : HasDerivAt (fun t : ℝ => -((2 - t) * Real.cos (ξ * t)) / ξ)
        (-((-1) * Real.cos (ξ * x) + (2 - x) * (-Real.sin (ξ * x) * ξ)) / ξ) x :=
      ((h2x.fun_mul hξx.cos).fun_neg).div_const ξ
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (ξ * t) / ξ ^ 2)
        (Real.cos (ξ * x) * ξ / ξ ^ 2) x :=
      hξx.sin.div_const (ξ ^ 2)
    have hval : -((-1) * Real.cos (ξ * x) + (2 - x) * (-Real.sin (ξ * x) * ξ)) / ξ -
        Real.cos (ξ * x) * ξ / ξ ^ 2 = (2 - x) * Real.sin (ξ * x) := by
      field_simp [hξ]
      ring
    simpa only [hval] using h1.fun_sub h2
  have hcont : Continuous (fun x : ℝ => (2 - x) * Real.sin (ξ * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable 1 2)]
  dsimp only [F]
  rw [mul_comm ξ 2, mul_one]
  ring

private lemma integral_ramp_mul_sin {ε ξ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hξ : ξ ≠ 0) :
    ∫ x : ℝ, ramp ε x * Real.sin (ξ * x) =
      (1 / ξ) * (Real.sin (ξ * ε) / (ξ * ε) - (Real.sin (2 * ξ) - Real.sin ξ) / ξ) := by
  have hcompl : ∀ x : ℝ, x ∉ Set.Ioc (0 : ℝ) 2 → ramp ε x * Real.sin (ξ * x) = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · simp [ramp_eq_zero_of_le_zero hε0 hx]
    · simp [ramp_eq_zero_of_two_le hx.le]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hcont : Continuous (fun x : ℝ => ramp ε x * Real.sin (ξ * x)) :=
    (ramp_continuous ε).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 ε)
        (hcont.intervalIntegrable ε 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable ε 1)
        (hcont.intervalIntegrable 1 2)]
  have hI1 : ∫ x in (0 : ℝ)..ε, ramp ε x * Real.sin (ξ * x) =
      ∫ x in (0 : ℝ)..ε, (x / ε) * Real.sin (ξ * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hε0.le] at hx
    rw [ramp_eq_on_Icc_zero_eps hε0 hε1 hx.1 hx.2]
  have hI2 : ∫ x in ε..(1 : ℝ), ramp ε x * Real.sin (ξ * x) =
      ∫ x in ε..(1 : ℝ), (1 : ℝ) * Real.sin (ξ * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hε1] at hx
    rw [ramp_eq_on_Icc_eps_one hε0 hx.1 hx.2]
  have hI3 : ∫ x in (1 : ℝ)..2, ramp ε x * Real.sin (ξ * x) =
      ∫ x in (1 : ℝ)..2, (2 - x) * Real.sin (ξ * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    rw [ramp_eq_on_Icc_one_two hε0 hε1 hx.1 hx.2]
  rw [hI1, hI2, hI3, integral_piece1 hε0 hξ, integral_piece2 hξ, integral_piece3 hξ]
  field [hε0.ne', hξ]

/-!
Integrability of countable L1-convergent series
-/

private lemma integrable_tsum_of_summable_integral_norm {F : ℕ → ℝ → ℝ}
    (hF_int : ∀ k, Integrable (F k)) (hsum : Summable (fun k => ∫ x : ℝ, ‖F k x‖)) :
    Integrable (fun x : ℝ => ∑' k : ℕ, F k x) := by
  have hlen : ∀ k : ℕ, ∫⁻ x : ℝ, ‖F k x‖ₑ = ENNReal.ofReal (∫ x : ℝ, ‖F k x‖) :=
    fun k => (ofReal_integral_norm_eq_lintegral_enorm (hF_int k)).symm
  have hlt : ∫⁻ x : ℝ, ∑' k : ℕ, ‖F k x‖ₑ < ∞ := by
    rw [lintegral_tsum (fun k => (hF_int k).aestronglyMeasurable.enorm)]
    simp_rw [hlen]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hfin : HasFiniteIntegral (fun x : ℝ => ∑' k : ℕ, F k x) volume := by
    rw [hasFiniteIntegral_iff_enorm]
    exact (lintegral_mono fun x => enorm_tsum_le_tsum_enorm).trans_lt hlt
  have hsumm_ae : ∀ᵐ x : ℝ, Summable (fun k : ℕ => F k x) := by
    have h1 : ∀ᵐ x : ℝ, ∑' k : ℕ, ‖F k x‖ₑ < ∞ :=
      ae_lt_top' (AEMeasurable.tsum fun k => (hF_int k).aestronglyMeasurable.enorm) hlt.ne
    exact h1.mono fun x hx => Summable.of_enorm hx.ne
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ∑' k : ℕ, F k x) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => ∑ k ∈ Finset.range n, F k x)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hF_int k).aestronglyMeasurable) ?_
    exact hsumm_ae.mono fun x hx => hx.hasSum.tendsto_sum_nat
  exact ⟨hmeas, hfin⟩

/-!
The explicit counterexample in bounded W^{1,1}(R)
-/

noncomputable def eps (k : ℕ) : ℝ :=
  Real.exp (- ((4 : ℝ) ^ (k + 1)))

noncomputable def wt (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1)

noncomputable def counterF (x : ℝ) : ℝ :=
  ∑' k : ℕ, wt k * ramp (eps k) x

noncomputable def counterG (x : ℝ) : ℝ :=
  ∑' k : ℕ, wt k * rampDeriv (eps k) x

private lemma eps_pos (k : ℕ) : 0 < eps k :=
  Real.exp_pos _

private lemma eps_le_one (k : ℕ) : eps k ≤ 1 := by
  rw [eps, ← Real.exp_zero]
  exact Real.exp_le_exp.2 (neg_nonpos.2 (by positivity))

private lemma eps_antitone : Antitone eps := by
  intro j k hjk
  unfold eps
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.add_le_add_right hjk 1)

private lemma wt_pos (k : ℕ) : 0 < wt k := by
  unfold wt
  positivity

private lemma wt_nonneg (k : ℕ) : 0 ≤ wt k :=
  (wt_pos k).le

private lemma summable_wt : Summable wt := by
  have h : wt = fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    funext fun k => by unfold wt; rw [pow_succ']
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2)

private lemma tsum_wt : ∑' k : ℕ, wt k = 1 := by
  have h : wt = fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    funext fun k => by unfold wt; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma tsum_wt_shift (m : ℕ) : ∑' j : ℕ, wt (j + m) = (1 / 2 : ℝ) ^ m := by
  have h : (fun j : ℕ => wt (j + m)) = fun j : ℕ => (1 / 2 : ℝ) ^ m * wt j := by
    ext j
    unfold wt
    rw [show j + m + 1 = m + (j + 1) by omega, pow_add]
  rw [h, tsum_mul_left, tsum_wt, mul_one]

private lemma summable_wt_ramp (x : ℝ) : Summable (fun k : ℕ => wt k * ramp (eps k) x) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (wt_nonneg k) (ramp_nonneg _ _)) (fun k => ?_) summable_wt
  calc
    wt k * ramp (eps k) x ≤ wt k * 1 :=
      mul_le_mul_of_nonneg_left (ramp_le_one _ _) (wt_nonneg k)
    _ = wt k := mul_one _

private lemma integral_norm_wt_ramp_le (k : ℕ) :
    ∫ x : ℝ, ‖wt k * ramp (eps k) x‖ ≤ wt k * 2 := by
  have hnorm : (fun x : ℝ => ‖wt k * ramp (eps k) x‖) = fun x : ℝ => wt k * ‖ramp (eps k) x‖ := by
    ext x
    rw [norm_mul, Real.norm_of_nonneg (wt_nonneg k)]
  rw [hnorm, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_ramp_le (eps_pos k)) (wt_nonneg k)

private lemma integral_norm_wt_rampDeriv_le (k : ℕ) :
    ∫ x : ℝ, ‖wt k * rampDeriv (eps k) x‖ ≤ wt k * 2 := by
  have hnorm : (fun x : ℝ => ‖wt k * rampDeriv (eps k) x‖) =
      fun x : ℝ => wt k * ‖rampDeriv (eps k) x‖ := by
    ext x
    rw [norm_mul, Real.norm_of_nonneg (wt_nonneg k)]
  rw [hnorm, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_rampDeriv_le (eps_pos k)) (wt_nonneg k)

lemma counterF_integrable : Integrable counterF := by
  refine integrable_tsum_of_summable_integral_norm
    (fun k => (ramp_integrable (eps_pos k)).const_mul (wt k)) ?_
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    integral_norm_wt_ramp_le (summable_wt.mul_right 2)

lemma counterG_integrable : Integrable counterG := by
  refine integrable_tsum_of_summable_integral_norm
    (fun k => (rampDeriv_integrable (eps k)).const_mul (wt k)) ?_
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    integral_norm_wt_rampDeriv_le (summable_wt.mul_right 2)

lemma counterF_bounded : ∃ M : ℝ, ∀ x : ℝ, |counterF x| ≤ M := by
  refine ⟨1, fun x => ?_⟩
  have h0 : 0 ≤ counterF x :=
    tsum_nonneg fun k => mul_nonneg (wt_nonneg k) (ramp_nonneg _ _)
  have h1 : counterF x ≤ 1 := by
    rw [← tsum_wt]
    refine (summable_wt_ramp x).tsum_le_tsum (fun k => ?_) summable_wt
    calc
      wt k * ramp (eps k) x ≤ wt k * 1 :=
        mul_le_mul_of_nonneg_left (ramp_le_one _ _) (wt_nonneg k)
      _ = wt k := mul_one _
  rw [abs_of_nonneg h0]
  exact h1

private lemma counterF_ftc_of_le {a b : ℝ} (hab : a ≤ b) :
    counterF b - counterF a = ∫ t in a..b, counterG t := by
  rw [intervalIntegral.integral_of_le hab]
  unfold counterG
  have hF_int : ∀ k : ℕ, Integrable (fun t : ℝ => wt k * rampDeriv (eps k) t)
      (volume.restrict (Set.Ioc a b)) :=
    fun k => ((rampDeriv_integrable (eps k)).const_mul (wt k)).integrableOn
  have hF_sum : Summable (fun k : ℕ => ∫ t in Set.Ioc a b, ‖wt k * rampDeriv (eps k) t‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (summable_wt.mul_right 2)
    have hle : ∫ t in Set.Ioc a b, ‖wt k * rampDeriv (eps k) t‖ ≤
        ∫ t : ℝ, ‖wt k * rampDeriv (eps k) t‖ :=
      setIntegral_le_integral ((rampDeriv_integrable (eps k)).const_mul (wt k)).norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    exact hle.trans (integral_norm_wt_rampDeriv_le k)
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : (fun k : ℕ => ∫ t in Set.Ioc a b, wt k * rampDeriv (eps k) t) =
      fun k : ℕ => wt k * ramp (eps k) b - wt k * ramp (eps k) a := by
    ext k
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
        ← ramp_ftc (eps_pos k) (eps_le_one k) a b, mul_sub]
  rw [hterm, (summable_wt_ramp b).tsum_sub (summable_wt_ramp a)]
  rfl

lemma counterF_ftc (a b : ℝ) : counterF b - counterF a = ∫ t in a..b, counterG t := by
  rcases le_total a b with hab | hba
  · exact counterF_ftc_of_le hab
  · rw [intervalIntegral.integral_symm, ← counterF_ftc_of_le hba]
    ring

/-!
Exact series representation of -(fourierTransformR counterF ξ).im for ξ > 0
-/

private lemma summable_wt_sinc {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun k : ℕ => wt k * (Real.sin (ξ * eps k) / (ξ * eps k))) := by
  refine Summable.of_norm_bounded summable_wt fun k => ?_
  have hu : 0 < ξ * eps k := mul_pos hξ (eps_pos k)
  rw [norm_mul, Real.norm_of_nonneg (wt_nonneg k), Real.norm_eq_abs, abs_div,
      abs_of_pos hu]
  have hsinc : |Real.sin (ξ * eps k)| / (ξ * eps k) ≤ 1 := by
    rw [div_le_one hu]
    exact (Real.abs_sin_le_abs (x := ξ * eps k)).trans_eq (abs_of_pos hu)
  calc
    wt k * (|Real.sin (ξ * eps k)| / (ξ * eps k)) ≤ wt k * 1 :=
      mul_le_mul_of_nonneg_left hsinc (wt_nonneg k)
    _ = wt k := mul_one _

private lemma neg_fourierTransformR_counterF_im {ξ : ℝ} (hξ : 0 < ξ) :
    -(OMA.S_mo_487140.fourierTransformR counterF ξ).im =
      (1 / ξ) * ((∑' k : ℕ, wt k * (Real.sin (ξ * eps k) / (ξ * eps k))) -
        (Real.sin (2 * ξ) - Real.sin ξ) / ξ) := by
  rw [fourierTransformR_im counterF_integrable ξ, neg_neg]
  have hmul : (fun x : ℝ => counterF x * Real.sin (ξ * x)) =
      fun x : ℝ => ∑' k : ℕ, wt k * ramp (eps k) x * Real.sin (ξ * x) := by
    ext x
    unfold counterF
    rw [← tsum_mul_right]
  rw [hmul]
  have hH_int : ∀ k : ℕ, Integrable (fun x : ℝ => wt k * ramp (eps k) x * Real.sin (ξ * x)) := by
    intro k
    refine ((ramp_integrable (eps_pos k)).const_mul (wt k)).norm.mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact ((continuous_const.mul (ramp_continuous (eps k))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      calc
        ‖wt k * ramp (eps k) x‖ * |Real.sin (ξ * x)| ≤ ‖wt k * ramp (eps k) x‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
        _ = ‖wt k * ramp (eps k) x‖ := mul_one _
  have hH_sum : Summable (fun k : ℕ => ∫ x : ℝ, ‖wt k * ramp (eps k) x * Real.sin (ξ * x)‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (summable_wt.mul_right 2)
    have hle : ∫ x : ℝ, ‖wt k * ramp (eps k) x * Real.sin (ξ * x)‖ ≤
        ∫ x : ℝ, ‖wt k * ramp (eps k) x‖ := by
      refine integral_mono (hH_int k).norm
        ((ramp_integrable (eps_pos k)).const_mul (wt k)).norm fun x => ?_
      rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      calc
        ‖wt k * ramp (eps k) x‖ * |Real.sin (ξ * x)| ≤ ‖wt k * ramp (eps k) x‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
        _ = ‖wt k * ramp (eps k) x‖ := mul_one _
    exact hle.trans (integral_norm_wt_ramp_le k)
  rw [← integral_tsum_of_summable_integral_norm hH_int hH_sum]
  have hterm : (fun k : ℕ => ∫ x : ℝ, wt k * ramp (eps k) x * Real.sin (ξ * x)) =
      fun k : ℕ => (1 / ξ) *
        (wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) -
         wt k * ((Real.sin (2 * ξ) - Real.sin ξ) / ξ)) := by
    ext k
    have hassoc : (fun x : ℝ => wt k * ramp (eps k) x * Real.sin (ξ * x)) =
        fun x : ℝ => wt k * (ramp (eps k) x * Real.sin (ξ * x)) := by
      ext x; ring
    rw [hassoc, integral_const_mul, integral_ramp_mul_sin (eps_pos k) (eps_le_one k) hξ.ne']
    ring
  rw [hterm, tsum_mul_left,
      (summable_wt_sinc hξ).tsum_sub (summable_wt.mul_right _),
      tsum_mul_right, tsum_wt, one_mul]

/-!
Lower bound on high-frequency blocks I_m and non-integrability
-/

noncomputable def aM (m : ℕ) : ℝ :=
  100 * (2 : ℝ) ^ (m + 1) / eps (m - 1)

noncomputable def bM (m : ℕ) : ℝ :=
  1 / eps m

private lemma aM_pos (m : ℕ) : 0 < aM m :=
  div_pos (by positivity) (eps_pos (m - 1))

private lemma bM_pos (m : ℕ) : 0 < bM m :=
  div_pos zero_lt_one (eps_pos m)

private lemma log_bM_div_aM_ge {m : ℕ} (hm : 4 ≤ m) :
    (4 : ℝ) ^ m ≤ Real.log (bM m / aM m) := by
  have hfrac : bM m / aM m = eps (m - 1) / (eps m * (100 * (2 : ℝ) ^ (m + 1))) := by
    unfold aM bM
    field [(eps_pos m).ne', (eps_pos (m - 1)).ne']
  rw [hfrac, Real.log_div (eps_pos (m - 1)).ne' (mul_ne_zero (eps_pos m).ne' (by positivity)),
      Real.log_mul (eps_pos m).ne' (by positivity),
      Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) (by positivity),
      Real.log_pow]
  unfold eps
  rw [Real.log_exp, Real.log_exp, Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hlog100 : Real.log 100 ≤ 99 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmlog2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans_eq (mul_one _)
  have h4m : 100 + (m : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
    have h4all : ∀ k : ℕ, 4 ≤ k → 100 + (k : ℝ) ≤ 2 * (4 : ℝ) ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        push_cast
        rw [pow_succ']
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact h4all m hm
  linarith

private lemma aM_lt_bM {m : ℕ} (hm : 4 ≤ m) : aM m < bM m := by
  have hlog_pos : 0 < Real.log (bM m / aM m) :=
    lt_of_lt_of_le (by positivity) (log_bM_div_aM_ge hm)
  have hgt1 : 1 < bM m / aM m :=
    (Real.log_pos_iff (div_nonneg (bM_pos m).le (aM_pos m).le)).1 hlog_pos
  exact (one_lt_div (aM_pos m)).1 hgt1

private lemma sin_div_ge_half {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 / 2 ≤ Real.sin u / u := by
  rw [le_div_iff₀ hu0]
  have hcube : Real.sin u > u - u ^ 3 / 6 := Real.sin_gt_sub_cube hu0
  have hu3 : u ^ 3 ≤ u := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

private lemma norm_fourierTransformR_ge {m : ℕ} (hm : 4 ≤ m) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (aM m) (bM m)) :
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (1 / ξ) ≤
      ‖OMA.S_mo_487140.fourierTransformR counterF ξ‖ := by
  have hξpos : 0 < ξ := lt_of_lt_of_le (aM_pos m) hξ.1
  have hbig_pos : 0 < 100 * (2 : ℝ) ^ (m + 1) := by positivity
  have hξ_ge_big : 100 * (2 : ℝ) ^ (m + 1) ≤ ξ := by
    have h1 : 100 * (2 : ℝ) ^ (m + 1) ≤ aM m := by
      unfold aM
      rw [le_div_iff₀ (eps_pos (m - 1))]
      calc
        100 * (2 : ℝ) ^ (m + 1) * eps (m - 1) ≤ 100 * (2 : ℝ) ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left (eps_le_one (m - 1)) hbig_pos.le
        _ = 100 * (2 : ℝ) ^ (m + 1) := mul_one _
    exact h1.trans hξ.1
  have hsplit : (∑ k ∈ Finset.range m, wt k * (Real.sin (ξ * eps k) / (ξ * eps k))) +
      (∑' j : ℕ, wt (j + m) * (Real.sin (ξ * eps (j + m)) / (ξ * eps (j + m)))) =
      ∑' k : ℕ, wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) :=
    (summable_wt_sinc hξpos).sum_add_tsum_nat_add m
  have hmain : (1 / 2 : ℝ) ^ (m + 1) ≤
      ∑' j : ℕ, wt (j + m) * (Real.sin (ξ * eps (j + m)) / (ξ * eps (j + m))) := by
    have hsumm_shift : Summable
        (fun j : ℕ => wt (j + m) * (Real.sin (ξ * eps (j + m)) / (ξ * eps (j + m)))) :=
      (summable_nat_add_iff m).2 (summable_wt_sinc hξpos)
    have hsumm_lb : Summable (fun j : ℕ => wt (j + m) * (1 / 2 : ℝ)) :=
      ((summable_nat_add_iff m).2 summable_wt).mul_right (1 / 2)
    have hle : ∑' j : ℕ, wt (j + m) * (1 / 2 : ℝ) ≤
        ∑' j : ℕ, wt (j + m) * (Real.sin (ξ * eps (j + m)) / (ξ * eps (j + m))) := by
      refine hsumm_lb.tsum_le_tsum (fun j => ?_) hsumm_shift
      have hu0 : 0 < ξ * eps (j + m) := mul_pos hξpos (eps_pos _)
      have hu1 : ξ * eps (j + m) ≤ 1 := by
        have heps : eps (j + m) ≤ eps m := eps_antitone (Nat.le_add_left m j)
        calc
          ξ * eps (j + m) ≤ ξ * eps m := mul_le_mul_of_nonneg_left heps hξpos.le
          _ ≤ bM m * eps m := mul_le_mul_of_nonneg_right hξ.2 (eps_pos m).le
          _ = 1 := by unfold bM; rw [one_div]; exact inv_mul_cancel₀ (eps_pos m).ne'
      exact mul_le_mul_of_nonneg_left (sin_div_ge_half hu0 hu1) (wt_nonneg _)
    calc
      (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := by rw [pow_succ]
      _ = (∑' j : ℕ, wt (j + m)) * (1 / 2 : ℝ) := by rw [tsum_wt_shift m]
      _ = ∑' j : ℕ, wt (j + m) * (1 / 2 : ℝ) := by rw [tsum_mul_right]
      _ ≤ _ := hle
  have hlow : -(1 / (100 * (2 : ℝ) ^ (m + 1))) ≤
      ∑ k ∈ Finset.range m, wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) := by
    have hterm_ge : ∀ k ∈ Finset.range m,
        -(1 / (100 * (2 : ℝ) ^ (m + 1))) * wt k ≤
          wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) := by
      intro k hk
      have hkm : k ≤ m - 1 := by
        have hklt : k < m := Finset.mem_range.1 hk
        omega
      have heps : eps (m - 1) ≤ eps k := eps_antitone hkm
      have hu_ge : 100 * (2 : ℝ) ^ (m + 1) ≤ ξ * eps k := by
        calc
          100 * (2 : ℝ) ^ (m + 1) = aM m * eps (m - 1) := by
            unfold aM
            exact (div_mul_cancel₀ _ (eps_pos (m - 1)).ne').symm
          _ ≤ ξ * eps (m - 1) := mul_le_mul_of_nonneg_right hξ.1 (eps_pos _).le
          _ ≤ ξ * eps k := mul_le_mul_of_nonneg_left heps hξpos.le
      have hu0 : 0 < ξ * eps k := lt_of_lt_of_le hbig_pos hu_ge
      have habs : |Real.sin (ξ * eps k) / (ξ * eps k)| ≤ 1 / (100 * (2 : ℝ) ^ (m + 1)) := by
        rw [abs_div, abs_of_pos hu0]
        calc
          |Real.sin (ξ * eps k)| / (ξ * eps k) ≤ 1 / (ξ * eps k) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu0.le
          _ ≤ 1 / (100 * (2 : ℝ) ^ (m + 1)) :=
            (one_div_le_one_div hu0 hbig_pos).2 hu_ge
      have hlb : -(1 / (100 * (2 : ℝ) ^ (m + 1))) ≤ Real.sin (ξ * eps k) / (ξ * eps k) :=
        (abs_le.1 habs).1
      calc
        -(1 / (100 * (2 : ℝ) ^ (m + 1))) * wt k = wt k * (-(1 / (100 * (2 : ℝ) ^ (m + 1)))) := by
          ring
        _ ≤ wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) :=
          mul_le_mul_of_nonneg_left hlb (wt_nonneg k)
    have hsum_wt_le : ∑ k ∈ Finset.range m, wt k ≤ 1 := by
      rw [← tsum_wt]
      exact summable_wt.sum_le_tsum (Finset.range m) (fun k _ => wt_nonneg k)
    calc
      -(1 / (100 * (2 : ℝ) ^ (m + 1)))
        = -(1 / (100 * (2 : ℝ) ^ (m + 1))) * 1 := by ring
      _ ≤ -(1 / (100 * (2 : ℝ) ^ (m + 1))) * ∑ k ∈ Finset.range m, wt k := by
          have hneg : -(1 / (100 * (2 : ℝ) ^ (m + 1))) ≤ 0 :=
            neg_nonpos.2 (one_div_nonneg.2 hbig_pos.le)
          exact mul_le_mul_of_nonpos_left hsum_wt_le hneg
      _ = ∑ k ∈ Finset.range m, (-(1 / (100 * (2 : ℝ) ^ (m + 1))) * wt k) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range m, wt k * (Real.sin (ξ * eps k) / (ξ * eps k)) :=
          Finset.sum_le_sum hterm_ge
  have htail : (Real.sin (2 * ξ) - Real.sin ξ) / ξ ≤ 2 / (100 * (2 : ℝ) ^ (m + 1)) := by
    have hdiff : Real.sin (2 * ξ) - Real.sin ξ ≤ 2 := by
      have h1 := abs_le.1 (Real.abs_sin_le_one (2 * ξ))
      have h2 := abs_le.1 (Real.abs_sin_le_one ξ)
      linarith
    have h1 : (Real.sin (2 * ξ) - Real.sin ξ) / ξ ≤ 2 / ξ :=
      div_le_div_of_nonneg_right hdiff hξpos.le
    have h2 : 2 / ξ ≤ 2 / (100 * (2 : ℝ) ^ (m + 1)) := by
      rw [show (2 : ℝ) / ξ = 2 * (1 / ξ) by ring,
          show (2 : ℝ) / (100 * (2 : ℝ) ^ (m + 1)) = 2 * (1 / (100 * (2 : ℝ) ^ (m + 1))) by ring]
      exact mul_le_mul_of_nonneg_left ((one_div_le_one_div hξpos hbig_pos).2 hξ_ge_big)
        (by norm_num)
    exact h1.trans h2
  have hinner : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
      (∑' k : ℕ, wt k * (Real.sin (ξ * eps k) / (ξ * eps k))) -
        (Real.sin (2 * ξ) - Real.sin ξ) / ξ := by
    rw [← hsplit]
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ (m + 1) := one_div_pow 2 (m + 1)
    have h97 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
        (1 / 2 : ℝ) ^ (m + 1) - 1 / (100 * (2 : ℝ) ^ (m + 1)) -
          2 / (100 * (2 : ℝ) ^ (m + 1)) := by
      rw [hpow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have h100 : 1 / (100 * (2 : ℝ) ^ (m + 1)) = (1 / 100) * (1 / (2 : ℝ) ^ (m + 1)) := by
        field [h2pos.ne']
      have h200 : 2 / (100 * (2 : ℝ) ^ (m + 1)) = (2 / 100) * (1 / (2 : ℝ) ^ (m + 1)) := by
        field [h2pos.ne']
      rw [h100, h200]
      have hinvpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) := one_div_pos.2 h2pos
      linarith
    linarith
  have him_lb : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (1 / ξ) ≤
      -(OMA.S_mo_487140.fourierTransformR counterF ξ).im := by
    rw [neg_fourierTransformR_counterF_im hξpos, mul_comm ((1 / 2 : ℝ) * _)]
    exact mul_le_mul_of_nonneg_left hinner (one_div_nonneg.2 hξpos.le)
  exact him_lb.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

lemma counterexample_not_integrable :
    ¬ Integrable (OMA.S_mo_487140.fourierTransformR counterF) := by
  intro hInt
  set C : ℝ := ∫ ξ : ℝ, ‖OMA.S_mo_487140.fourierTransformR counterF ξ‖
  have hbound : ∀ m : ℕ, 4 ≤ m → (2 : ℝ) ^ m / 4 ≤ C := by
    intro m hm
    have hab : aM m ≤ bM m := (aM_lt_bM hm).le
    have hcont : ContinuousOn (fun ξ : ℝ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (1 / ξ))
        (Set.Icc (aM m) (bM m)) := by
      refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
      intro ξ hξ
      exact (lt_of_lt_of_le (aM_pos m) hξ.1).ne'
    calc
      (2 : ℝ) ^ m / 4
        = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m := by
            rw [pow_succ, one_div_pow]
            have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
              rw [← mul_pow]
              norm_num
            rw [h4]
            have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
            field [h2m]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * Real.log (bM m / aM m) :=
            mul_le_mul_of_nonneg_left (log_bM_div_aM_ge hm) (by positivity)
      _ = ∫ ξ in aM m..bM m, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (1 / ξ) := by
            rw [intervalIntegral.integral_const_mul,
                integral_one_div_of_pos (aM_pos m) (bM_pos m)]
      _ ≤ ∫ ξ in aM m..bM m, ‖OMA.S_mo_487140.fourierTransformR counterF ξ‖ :=
            intervalIntegral.integral_mono_on hab
              (hcont.intervalIntegrable_of_Icc hab)
              hInt.norm.intervalIntegrable
              (fun ξ hξ => norm_fourierTransformR_ge hm hξ)
      _ = ∫ ξ in Set.Ioc (aM m) (bM m), ‖OMA.S_mo_487140.fourierTransformR counterF ξ‖ :=
            intervalIntegral.integral_of_le hab
      _ ≤ C :=
            setIntegral_le_integral hInt.norm (Eventually.of_forall fun _ => norm_nonneg _)
  have hpow : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C + 4)
  let m : ℕ := max N 4
  have hm4 : 4 ≤ m := le_max_right N 4
  have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N 4
  have hle : (2 : ℝ) ^ m / 4 ≤ C := hbound m hm4
  have hlt : (m : ℝ) < (2 : ℝ) ^ m := hpow m
  linarith

end OMA.S_mo_487140_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487140.main) := by
  intro h
  exact OMA.S_mo_487140_proof.counterexample_not_integrable
    (h OMA.S_mo_487140_proof.counterF OMA.S_mo_487140_proof.counterG
      OMA.S_mo_487140_proof.counterF_integrable
      OMA.S_mo_487140_proof.counterG_integrable
      OMA.S_mo_487140_proof.counterF_bounded
      OMA.S_mo_487140_proof.counterF_ftc)
