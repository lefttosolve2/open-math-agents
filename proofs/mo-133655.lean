import OMAStatements.S_mo_133655

open OMA.S_mo_133655
open scoped NNReal ContDiff

private noncomputable def profile (x : ℝ) : ℝ := 3 + Real.sqrt |x|

private noncomputable def primitive : ℕ → ℝ → ℝ
  | 0 => profile
  | n + 1 => fun x => ∫ t in (0 : ℝ)..x, primitive n t

private theorem primitive_hasDeriv (n : ℕ) (hc : Continuous (primitive n)) (x : ℝ) :
    HasDerivAt (primitive (n + 1)) (primitive n x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem primitive_regular (n : ℕ) : ContDiff ℝ (n : ℕ∞ω) (primitive n) := by
  induction n with
  | zero =>
      exact contDiff_zero.mpr (continuous_const.add (Real.continuous_sqrt.comp continuous_abs))
  | succ n ih =>
      have hderiv := primitive_hasDeriv n ih.continuous
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      exact ⟨fun x => (hderiv x).differentiableAt, by simp,
        (funext fun x => (hderiv x).deriv).symm ▸ ih⟩

private theorem primitive_iterated (n : ℕ) : iteratedDeriv n (primitive n) = profile := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
      have hderiv := primitive_hasDeriv n (primitive_regular n).continuous
      rw [iteratedDeriv_succ', funext fun x => (hderiv x).deriv, ih]

private noncomputable def solutionFun : Plane → ℝ := primitive 4 ∘ EuclideanSpace.proj 0

private theorem fourth_eval (x : Plane) (m : Fin 4 → Plane) :
    iteratedFDeriv ℝ 4 solutionFun x m = (∏ i, m i 0) * profile (x 0) := by
  rw [solutionFun, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).iteratedFDeriv_comp_right
    (primitive_regular 4) x (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, primitive_iterated]
  rfl

private theorem pure_first (x : Plane) : pureDerivative 4 solutionFun x 0 = profile (x 0) := by
  simp [pureDerivative, fourth_eval]

private theorem operator_eval (x : Plane) : ellipticOperator solutionFun x = profile (x 0) := by
  rw [ellipticOperator, pure_first]
  simp [pureDerivative, fourth_eval]

private theorem sqrt_xy_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  have hs : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
    rcases le_total a b with hab | hab
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      have h := Real.sqrt_le_sqrt hab
      nlinarith [mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have h := Real.sqrt_le_sqrt hab
      nlinarith [mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr h)]
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

private theorem coordinate_dist (x y : Plane) :
    |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y) 0

private theorem profile_bound (x y : Plane) :
    |profile (x 0) - profile (y 0)| ≤ (dist x y) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, profile, profile]
  have heq : 3 + Real.sqrt |x 0| - (3 + Real.sqrt |y 0|) =
      Real.sqrt |x 0| - Real.sqrt |y 0| := by ring
  rw [heq]
  exact (sqrt_xy_bound (abs_nonneg _) (abs_nonneg _)).trans <|
    Real.sqrt_le_sqrt ((abs_abs_sub_abs_le_abs_sub _ _).trans (coordinate_dist x y))

private theorem holder_from_dist {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {p : ℝ≥0} {s : Set E} {f : E → F}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist x y ^ (p : ℝ)) :
    HolderOnWith 1 p f s := by
  intro x hx y hy
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg p.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem fourth_holder (s : Set Plane) :
    HolderOnWith 1 (⟨1 / 2, by norm_num⟩ : ℝ≥0) (iteratedFDeriv ℝ 4 solutionFun) s := by
  apply holder_from_dist
  intro x _ y _
  rw [dist_eq_norm]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [_root_.sub_apply, fourth_eval, fourth_eval, ← mul_sub, norm_mul, mul_comm]
  have hp : ‖∏ i, m i 0‖ ≤ ∏ i, ‖m i‖ := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (m i) 0
  exact mul_le_mul (profile_bound x y) hp (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)

private theorem norm_small (g : Plane → ℝ)
    (hg : ∀ x, g x = 3 - profile (x 0)) :
    holderNorm (1 / 2) (Metric.ball 0 1) g ≤ 2 := by
  have h0 : (0 : Plane) ∈ Metric.ball (0 : Plane) 1 := by simp
  unfold holderNorm
  have ha : sSup {r | ∃ x ∈ Metric.ball (0 : Plane) 1, r = ‖g x‖} ≤ 1 := by
    refine csSup_le ?_ ?_
    · exact ⟨‖g 0‖, 0, h0, rfl⟩
    · rintro r ⟨x, hx, rfl⟩
      rw [hg, profile, sub_add_cancel_left, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by simpa using (coordinate_dist x 0).trans (Metric.mem_ball.mp hx).le)
  have hb : sSup {r | ∃ x ∈ Metric.ball (0 : Plane) 1, ∃ y ∈ Metric.ball (0 : Plane) 1,
      r = ‖g x - g y‖ / dist x y ^ (1 / 2 : ℝ)} ≤ 1 := by
    refine csSup_le ?_ ?_
    · exact ⟨0, 0, h0, 0, h0, by simp⟩
    · rintro r ⟨x, hx, y, hy, rfl⟩
      by_cases hxy : x = y
      · simp [hxy]
      · apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).mpr
        rw [one_mul, hg, hg, sub_sub_sub_cancel_left, Real.norm_eq_abs, abs_sub_comm]
        exact profile_bound x y
  linarith

private theorem norm_large (g : Plane → ℝ) (hg : ∀ x, g x = profile (x 0)) :
    3 ≤ holderNorm (1 / 2) (Metric.ball 0 1) g := by
  have h0 : (0 : Plane) ∈ Metric.ball (0 : Plane) 1 := by simp
  unfold holderNorm
  have ha : 3 ≤ sSup {r | ∃ x ∈ Metric.ball (0 : Plane) 1, r = ‖g x‖} := by
    apply le_csSup
    · refine ⟨4, ?_⟩
      rintro r ⟨x, hx, rfl⟩
      rw [hg, profile, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hh : Real.sqrt |x 0| ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt
          (by simpa using (coordinate_dist x 0).trans (Metric.mem_ball.mp hx).le)
      linarith
    · exact ⟨0, h0, by simp [hg, profile]⟩
  have hb : 0 ≤ sSup {r | ∃ x ∈ Metric.ball (0 : Plane) 1, ∃ y ∈ Metric.ball (0 : Plane) 1,
      r = ‖g x - g y‖ / dist x y ^ (1 / 2 : ℝ)} := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨x, _, y, _, rfl⟩
      by_cases hxy : x = y
      · simp [hxy]
      · apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).mpr
        simpa [hg, Real.norm_eq_abs] using profile_bound x y
    · exact ⟨0, h0, 0, h0, by simp⟩
  linarith

private theorem not_fourth_holder (C : ℝ≥0) :
    ¬ HolderOnWith C (⟨3 / 4, by norm_num⟩ : ℝ≥0) (iteratedFDeriv ℝ 4 solutionFun)
        (Metric.ball 0 (1 / 2)) := by
  intro h
  let r : ℝ := 1 / (4 * ((C : ℝ) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [C.coe_nonneg]
  have hsmall : r ^ 4 < 1 / 2 := by
    have hp := pow_le_pow_left₀ hr.le hrle 4
    norm_num at hp
    linarith
  let x : Plane := EuclideanSpace.single 0 (r ^ 4)
  have hxd : dist x 0 = r ^ 4 := by
    simp [x, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hr]
  have hx : x ∈ Metric.ball (0 : Plane) (1 / 2) := by
    rw [Metric.mem_ball, hxd]
    exact hsmall
  have h0 : (0 : Plane) ∈ Metric.ball (0 : Plane) (1 / 2) := by simp
  have hh := h.dist_le hx h0
  rw [hxd, dist_eq_norm] at hh
  change _ ≤ (C : ℝ) * (r ^ 4) ^ (3 / 4 : ℝ) at hh
  have e := (iteratedFDeriv ℝ 4 solutionFun x - iteratedFDeriv ℝ 4 solutionFun 0).le_opNorm
    (fun _ => EuclideanSpace.single 0 1)
  simp only [_root_.sub_apply, PiLp.norm_single, norm_one,
    Finset.prod_const_one, mul_one] at e
  change ‖pureDerivative 4 solutionFun x 0 - pureDerivative 4 solutionFun 0 0‖ ≤ _ at e
  have hsqrt : Real.sqrt (r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hval : Real.sqrt |x 0| = r ^ 2 := by
    simpa [x, abs_of_nonneg (pow_nonneg hr.le 4)] using hsqrt
  rw [pure_first, pure_first, profile, profile, hval] at e
  simp at e
  have hp : (r ^ 4) ^ (3 / 4 : ℝ) = r ^ 3 := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  rw [hp] at hh
  have hcr : (C : ℝ) * r < 1 := by
    dsimp [r]
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith [C.coe_nonneg])
  have hv : (C : ℝ) * r ^ 3 < r ^ 2 := by
    calc
      (C : ℝ) * r ^ 3 = ((C : ℝ) * r) * r ^ 2 := by ring
      _ < r ^ 2 := by simpa using mul_lt_mul_of_pos_right hcr (pow_pos hr 2)
  exact (not_le_of_gt hv) (e.trans hh)

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_133655.main := by
  constructor
  · intro ξ
    have h := EuclideanSpace.real_norm_sq_eq ξ
    rw [Fin.sum_univ_two] at h
    rw [show ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 by ring, h]
    nlinarith [sq_nonneg (ξ 0 ^ 2 - ξ 1 ^ 2)]
  · refine ⟨primitive 4, fun z => 3 - z.2.2, fun _ => 3, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 / 2 : ℝ) < 3 / 4
      norm_num
    · change (3 / 4 : ℝ) < 1
      norm_num
    · intro z
      refine ⟨1 / 2, by norm_num, 1, holder_from_dist ?_⟩
      intro x hx y hy
      have hsmall : dist x y ≤ 1 := by
        have h := dist_triangle_right x y z
        linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
      by_cases he : x = y
      · simp [he, Real.rpow_nonneg]
      · have hdist : dist (3 - x.2.2) (3 - y.2.2) ≤ dist x y := by
          rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
          exact (le_max_right _ _).trans (le_max_right _ _)
        exact hdist.trans (by
          change dist x y ≤ dist x y ^ (3 / 4 : ℝ)
          nth_rw 1 [← Real.rpow_one (dist x y)]
          exact Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hsmall (by norm_num))
    · exact ⟨1, holder_from_dist (fun _ _ _ _ => by simp; positivity)⟩
    · change HolderRegular _ _ solutionFun
      have hu : ContDiff ℝ 4 solutionFun :=
        (primitive_regular 4).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact ⟨hu.contDiffOn, 1, fourth_holder _⟩
    · intro x _
      change ellipticOperator solutionFun x + jetNonlinearity (fun z => 3 - z.2.2) solutionFun x = 3
      rw [operator_eval, jetNonlinearity]
      dsimp only
      rw [pure_first]
      ring
    · change holderNorm (1 / 2) _ (jetNonlinearity (fun z => 3 - z.2.2) solutionFun) <
        holderNorm (1 / 2) _ (ellipticOperator solutionFun)
      apply lt_of_le_of_lt (norm_small _ ?_) (lt_of_lt_of_le (by norm_num) (norm_large _ operator_eval))
      intro x
      simp [jetNonlinearity, pure_first]
    · rintro ⟨_, C, h⟩
      exact not_fourth_holder C h
