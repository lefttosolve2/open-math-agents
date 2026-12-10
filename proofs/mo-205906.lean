import OMAStatements.S_mo_205906
import Mathlib

open MeasureTheory Set OMA.S_mo_205906

theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  intro a b σ l ha hb hσ
  let d (x : ℝ) := a * x ^ 2 + b
  let k := kernel a b σ
  have hdle (x : ℝ) : b ≤ d x := le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg x))
  have hd (x : ℝ) : 0 < d x := hb.trans_le (hdle x)
  have hk (x : ℝ) : 0 ≤ k x := by
    change 0 ≤ x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt (d x))
    have := hd x
    positivity
  have hdc : Continuous d := by unfold d; fun_prop
  have hkc : Continuous k := by
    change Continuous (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)) /
      (σ * Real.sqrt (d x)))
    apply Continuous.div (by fun_prop) (continuous_const.mul hdc.sqrt)
    intro x
    exact mul_ne_zero hσ.ne' (Real.sqrt_pos.2 (hd x)).ne'
  constructor
  · have hki : IntegrableOn k (Ioi 0) := by
      have hg := (integrableOn_rpow_mul_exp_neg_mul_sq
        (b := 1 / σ ^ 2) (by positivity) (s := (2 : ℕ)) (by norm_num)).mul_const
        (1 / (σ * Real.sqrt b))
      refine Integrable.mono' hg hkc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      change ‖k x‖ ≤ x ^ ((2 : ℕ) : ℝ) * Real.exp (-(1 / σ ^ 2) * x ^ 2) *
        (1 / (σ * Real.sqrt b))
      rw [Real.norm_eq_abs, abs_of_nonneg (hk x), Real.rpow_natCast]
      have he : -(1 / σ ^ 2) * x ^ 2 = -(x ^ 2 / σ ^ 2) := by ring
      rw [he, mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdle x)) hσ.le)
    let F (n : ℕ) (x : ℝ) := k x * ((-l / d x) ^ n / (n.factorial : ℝ))
    let B (n : ℕ) (x : ℝ) := k x * ((|l| / b) ^ n / (n.factorial : ℝ))
    have es (t : ℝ) : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp t
    have hB (x : ℝ) : HasSum (fun n => B n x) (k x * Real.exp (|l| / b)) :=
      (es (|l| / b)).mul_left (k x)
    have hF (n : ℕ) : Continuous (F n) :=
      hkc.mul (((continuous_const.div hdc (fun x => (hd x).ne')).pow n).div_const _)
    have hsum : HasSum (fun n => ∫ x in Ioi (0 : ℝ), F n x)
        (∫ x in Ioi (0 : ℝ), k x * Real.exp (-l / d x)) := by
      refine hasSum_integral_of_dominated_convergence B
        (fun n => (hF n).aestronglyMeasurable) ?_ ?_ ?_ ?_
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        have hbase : |l| / d x ≤ |l| / b :=
          div_le_div_of_nonneg_left (abs_nonneg _) hb (hdle x)
        simp only [F, B, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (hk x), abs_of_pos (hd x),
          abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ ↑n.factorial)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hbase n) (by positivity)) (hk x)
      · exact Filter.Eventually.of_forall fun x => (hB x).summable
      · have heq : (fun x => ∑' n, B n x) = fun x => k x * Real.exp (|l| / b) :=
          funext fun x => (hB x).tsum_eq
        rw [heq]
        exact hki.mul_const _
      · exact Filter.Eventually.of_forall fun x => (es (-l / d x)).mul_left (k x)
    have hcoeff (n : ℕ) :
        (∫ x in Ioi (0 : ℝ), F n x) = (-l) ^ n / (n.factorial : ℝ) * moment a b σ n := by
      rw [moment, ← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change k x * ((-l / d x) ^ n / (n.factorial : ℝ)) =
        (-l) ^ n / (n.factorial : ℝ) * (k x / d x ^ n)
      rw [div_pow]
      ring
    simp_rw [hcoeff] at hsum
    exact hsum.mul_left _
  · intro ha' n
    dsimp only
    set c : ℝ := b / a
    have hc : 0 < c := div_pos hb ha'
    have hac : a * c = b := by
      dsimp [c]
      field_simp
    let f (u : ℝ) := Real.sqrt c * Real.sqrt u
    let f' (u : ℝ) := Real.sqrt c * (1 / (2 * Real.sqrt u))
    have hf_sq (u : ℝ) (hu : 0 ≤ u) : f u ^ 2 = c * u := by
      simp only [f, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hu]
    have him : f '' Ioi (0 : ℝ) = Ioi 0 := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        change 0 < u at hu
        exact mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hu)
      · intro hx
        change 0 < x at hx
        refine ⟨x ^ 2 / c, div_pos (by positivity) hc, ?_⟩
        dsimp [f]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hx]
        field_simp [Real.sqrt_ne_zero'.2 hc]
    have hinj : InjOn f (Ioi 0) := by
      intro u hu v hv huv
      change 0 < u at hu
      change 0 < v at hv
      have h := congrArg (fun t : ℝ => t ^ 2) huv
      change f u ^ 2 = f v ^ 2 at h
      rw [hf_sq u hu.le, hf_sq v hv.le] at h
      exact mul_left_cancel₀ hc.ne' h
    have hder (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
        HasDerivWithinAt f (f' u) (Ioi (0 : ℝ)) u :=
      ((Real.hasDerivAt_sqrt (ne_of_gt hu)).const_mul (Real.sqrt c)).hasDerivWithinAt
    rw [moment, tricomiKernelIntegral, ← integral_const_mul]
    nth_rw 1 [← him]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change 0 < u at hu
    have hden : a * f u ^ 2 + b = b * (1 + u) := by
      rw [hf_sq u hu.le, ← mul_assoc, hac]
      ring
    have he : -(c * u / σ ^ 2) = -(c / σ ^ 2 * u) := by ring
    have hfp : 0 < f' u := by dsimp [f']; positivity
    change |f' u| * (kernel a b σ (f u) / (a * f u ^ 2 + b) ^ n) =
      c * Real.sqrt c / (2 * σ * Real.sqrt b * b ^ n) *
        (Real.sqrt u * Real.exp (-(c / σ ^ 2 * u)) /
          (Real.sqrt (1 + u) * (1 + u) ^ n))
    rw [abs_of_pos hfp, kernel, hden, hf_sq u hu.le, he, Real.sqrt_mul hb.le, mul_pow]
    rw [show c * u = c * (Real.sqrt u) ^ 2 by rw [Real.sq_sqrt hu.le]]
    dsimp [f']
    have hv : 0 < 1 + u := by positivity
    field_simp [hσ.ne', hb.ne', hv.ne', (Real.sqrt_pos.2 hb).ne',
      (Real.sqrt_pos.2 hu).ne', (Real.sqrt_pos.2 hv).ne']
