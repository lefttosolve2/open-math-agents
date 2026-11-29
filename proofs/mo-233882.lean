import OMAStatements.S_mo_233882

/-!
A shrinking smooth bump gives the counterexample in dimension five.
Source: https://mathoverflow.net/questions/233882
Credit: @MattGaiser
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_233882

abbrev E := EuclideanSpace ℝ (Fin 5)

noncomputable def bump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def center : E := EuclideanSpace.single 0 (1 / 2)

noncomputable def spike (r : ℝ) (x : E) : ℝ :=
  x 0 - 3 * bump ((r⁻¹) • (x - center))

theorem spike_smooth (r : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (spike r) := by
  unfold spike
  have h : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => (r⁻¹ : ℝ) • (x - center)) :=
    (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : E => r⁻¹)).smul
      (contDiff_id.sub (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : E => center)))
  exact (EuclideanSpace.proj (0 : Fin 5)).contDiff.sub (contDiff_const.mul (bump.contDiff.comp h))

theorem spike_center (r : ℝ) : spike r center = -(5 / 2 : ℝ) := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [spike, hb, center, PiLp.single_apply]
  norm_num

theorem spike_outside (r : ℝ) (hr : 0 < r) (x : E)
    (hx : r ≤ ‖x - center‖) : spike r x = x 0 := by
  have hnorm : (1 : ℝ) ≤ ‖r⁻¹ • (x - center)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have h := mul_le_mul_of_nonneg_left hx (le_of_lt (inv_pos.mpr hr))
    simpa [inv_mul_cancel₀ (ne_of_gt hr)] using h
  have hz : bump (r⁻¹ • (x - center)) = 0 := by
    apply bump.zero_of_le_dist
    simpa [bump, dist_zero_right] using hnorm
  simp [spike, hz]

theorem segment_level (f : E → ℝ) (hf : Continuous f) (a b : E) (t : ℝ)
    (ha : f a ≤ t) (hb : t ≤ f b) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, f ((1 - s) • a + s • b) = t := by
  let g : ℝ → ℝ := fun s => f ((1 - s) • a + s • b)
  have hg : Continuous g := by
    apply hf.comp
    fun_prop
  have ht : t ∈ Set.Icc (g 0) (g 1) := by simpa [g] using And.intro ha hb
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg.continuousOn ht
  exact ⟨s, hs, hst⟩

theorem bump_iterated_scale (r : ℝ) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun z : E => bump (r⁻¹ • (z - center))) x =
      (r⁻¹) ^ n • iteratedFDeriv ℝ n bump (r⁻¹ • (x - center)) := by
  calc
    _ = iteratedFDeriv ℝ n (fun w : E => bump (r⁻¹ • w)) (x - center) :=
      iteratedFDeriv_comp_sub (f := fun w : E => bump (r⁻¹ • w)) n center x
    _ = _ := congrFun (iteratedFDeriv_comp_const_smul r⁻¹ (bump.contDiff (n := n))) (x - center)

theorem integral_scale_shift (f : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∫ x : E, f (r⁻¹ • (x - center))) = r ^ 5 * (∫ x : E, f x) := by
  calc
    _ = ∫ x : E, f (r⁻¹ • x) := by
      simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (fun x : E => f (r⁻¹ • x)) (-center))
    _ = _ := by
      simpa [finrank_euclideanSpace, smul_eq_mul] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) f hr)

theorem integral_bump_deriv_sq (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∫ x : E, ‖iteratedFDeriv ℝ n (fun z : E => bump (r⁻¹ • (z - center))) x‖ ^ 2) =
    ((r⁻¹ ^ n) ^ 2) * (r ^ 5 * ∫ x : E, ‖iteratedFDeriv ℝ n bump x‖ ^ 2) := by
  calc
    _ = ∫ x : E, ((r⁻¹ ^ n) ^ 2) * ‖iteratedFDeriv ℝ n bump (r⁻¹ • (x - center))‖ ^ 2 := by
      congr 1
      funext x
      rw [bump_iterated_scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n)]
      ring
    _ = _ := by rw [integral_const_mul, integral_scale_shift (fun x : E => ‖iteratedFDeriv ℝ n bump x‖ ^ 2) r hr.le]

theorem bump_deriv_sq_integrable (n : ℕ) :
    Integrable (fun x : E => ‖iteratedFDeriv ℝ n bump x‖ ^ 2) := by
  have hc : Continuous (fun x : E => ‖iteratedFDeriv ℝ n bump x‖) :=
    ((bump.contDiff (n := n)).continuous_iteratedFDeriv le_rfl).norm
  have hs : HasCompactSupport (fun x : E => ‖iteratedFDeriv ℝ n bump x‖) :=
    (bump.hasCompactSupport.iteratedFDeriv n).norm
  have h := (hc.mul hc).integrable_of_hasCompactSupport (μ := volume) hs.mul_left
  convert h using 1
  funext x
  simp [pow_two]

theorem coord_hessian (x : E) :
    iteratedFDeriv ℝ 2 (fun z : E => z 0) x = 0 := by
  have heq : (fun z : E => z 0) = (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ) := rfl
  have hd : fderiv ℝ (fun z : E => z 0) = fun _ => (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ) := by
    funext z
    rw [heq]
    exact ContinuousLinearMap.fderiv _
  ext v
  rw [iteratedFDeriv_two_apply, hd]
  simp

theorem spike_hessian (r : ℝ) (x : E) :
    iteratedFDeriv ℝ 2 (spike r) x =
      -(3 : ℝ) • iteratedFDeriv ℝ 2 (fun z : E => bump (r⁻¹ • (z - center))) x := by
  let v : E → ℝ := fun z => bump (r⁻¹ • (z - center))
  have hv : ContDiff ℝ 2 v := by
    apply (bump.contDiff (n := 2)).comp
    exact (contDiff_const : ContDiff ℝ 2 (fun _ : E => r⁻¹)).smul
      (contDiff_id.sub (contDiff_const : ContDiff ℝ 2 (fun _ : E => center)))
  have hc : ContDiff ℝ 2 (fun z : E => z 0) := (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ).contDiff
  change iteratedFDeriv ℝ 2 ((fun z : E => z 0) - (3 : ℝ) • v) x = _
  have hcv : ContDiff ℝ 2 ((3 : ℝ) • v) := by
    convert hv.const_smul (3 : ℝ) using 1
    funext z; rfl
  rw [iteratedFDeriv_sub hc hcv]
  simp only [Pi.sub_apply, coord_hessian, zero_sub]
  rw [iteratedFDeriv_const_smul_apply hv.contDiffAt]
  simp [v]

theorem hessian_entry_bound (T : E [×2]→L[ℝ] ℝ) (i j : Fin 5) :
    |T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ ‖T‖ := by
  have h := T.le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  simpa [Real.norm_eq_abs, Fin.prod_univ_succ] using h

theorem spike_hess_bound (r : ℝ) (x : E) :
    hessSq 5 (spike r) x ≤
      225 * ‖iteratedFDeriv ℝ 2 (fun z : E => bump (r⁻¹ • (z - center))) x‖ ^ 2 := by
  let T := iteratedFDeriv ℝ 2 (fun z : E => bump (r⁻¹ • (z - center))) x
  unfold hessSq
  calc
    _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, 9 * ‖T‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have h := hessian_entry_bound T i j
      have hs : (|T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|) ^ 2 ≤ ‖T‖ ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
      rw [spike_hessian]
      simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
      rw [sq_abs] at hs
      calc
        _ = 9 * (T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2 := by ring
        _ ≤ 9 * ‖T‖ ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by simp; ring

theorem scaled_deriv_sq_integrable (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : E => ‖iteratedFDeriv ℝ n (fun z : E => bump (r⁻¹ • (z - center))) x‖ ^ 2) := by
  have h := ((bump_deriv_sq_integrable n).comp_smul (μ := volume) (inv_ne_zero (ne_of_gt hr))).comp_sub_right center
  have h' := h.const_mul ((r⁻¹ ^ n) ^ 2)
  convert h' using 1
  funext x
  rw [bump_iterated_scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n)]
  ring

theorem spike_hessian_integral_bound (r : ℝ) (hr : 0 < r) :
    (∫ x in Metric.ball (0 : E) 2, hessSq 5 (spike r) x) ≤
      225 * r * (∫ x : E, ‖iteratedFDeriv ℝ 2 bump x‖ ^ 2) := by
  let g : E → ℝ := fun x => 225 * ‖iteratedFDeriv ℝ 2 (fun z : E => bump (r⁻¹ • (z - center))) x‖ ^ 2
  have hgi : Integrable g := (scaled_deriv_sq_integrable r hr 2).const_mul 225
  calc
    _ ≤ ∫ x in Metric.ball (0 : E) 2, g x := by
      refine integral_mono_of_nonneg (f := fun x => hessSq 5 (spike r) x) (g := g) ?_ hgi.integrableOn ?_
      · exact Filter.Eventually.of_forall (by intro x; unfold hessSq; positivity)
      · exact Filter.Eventually.of_forall (spike_hess_bound r)
    _ ≤ ∫ x : E, g x := setIntegral_le_integral hgi (Filter.Eventually.of_forall (by intro x; dsimp [g]; positivity))
    _ = _ := by
      dsimp [g]
      rw [integral_const_mul, integral_bump_deriv_sq r hr 2]
      field_simp
      <;> ring

theorem bump_deriv_norm_integrable (n : ℕ) :
    Integrable (fun x : E => ‖iteratedFDeriv ℝ n bump x‖) := by
  exact ((bump.contDiff (n := n)).continuous_iteratedFDeriv le_rfl).norm.integrable_of_hasCompactSupport
    (bump.hasCompactSupport.iteratedFDeriv n).norm

theorem scaled_deriv_norm_integrable (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : E => ‖iteratedFDeriv ℝ n (fun z : E => bump (r⁻¹ • (z - center))) x‖) := by
  have h := ((bump_deriv_norm_integrable n).comp_smul (μ := volume) (inv_ne_zero (ne_of_gt hr))).comp_sub_right center
  have h' := h.const_mul (r⁻¹ ^ n)
  convert h' using 1
  funext x
  rw [bump_iterated_scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n)]

theorem integral_bump_deriv_norm (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∫ x : E, ‖iteratedFDeriv ℝ n (fun z : E => bump (r⁻¹ • (z - center))) x‖) =
    (r⁻¹ ^ n) * (r ^ 5 * ∫ x : E, ‖iteratedFDeriv ℝ n bump x‖) := by
  calc
    _ = ∫ x : E, (r⁻¹ ^ n) * ‖iteratedFDeriv ℝ n bump (r⁻¹ • (x - center))‖ := by
      congr 1
      funext x
      rw [bump_iterated_scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n)]
    _ = _ := by rw [integral_const_mul, integral_scale_shift (fun x : E => ‖iteratedFDeriv ℝ n bump x‖) r hr.le]

theorem spike_gradient (r : ℝ) (x : E) :
    fderiv ℝ (spike r) x = (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ) -
      (3 : ℝ) • fderiv ℝ (fun z : E => bump (r⁻¹ • (z - center))) x := by
  let v : E → ℝ := fun z => bump (r⁻¹ • (z - center))
  have hv : DifferentiableAt ℝ v x := by
    apply ((bump.contDiff (n := 1)).differentiable (by norm_num) _).comp
    fun_prop
  have hc : DifferentiableAt ℝ (fun z : E => z 0) x :=
    (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ).differentiableAt
  have hcv : DifferentiableAt ℝ ((3 : ℝ) • v) x := by
    convert hv.const_smul (3 : ℝ) using 1
  change fderiv ℝ ((fun z : E => z 0) - (3 : ℝ) • v) x = _
  rw [fderiv_sub hc hcv, fderiv_const_smul hv]
  have heq : (fun z : E => z 0) = (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ) := rfl
  have hd : fderiv ℝ (fun z : E => z 0) x = (EuclideanSpace.proj (0 : Fin 5) : E →L[ℝ] ℝ) := by
    rw [heq]
    exact ContinuousLinearMap.fderiv _
  rw [hd]

theorem deriv_coord_bound (f : E → ℝ) (x : E) (i : Fin 5) :
    |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  simpa [Real.norm_eq_abs, norm_iteratedFDeriv_one] using h

theorem spike_grad_bound (r : ℝ) (x : E) :
    |gradSq 5 (spike r) x - 1| ≤
      6 * ‖iteratedFDeriv ℝ 1 (fun z : E => bump (r⁻¹ • (z - center))) x‖ +
      45 * ‖iteratedFDeriv ℝ 1 (fun z : E => bump (r⁻¹ • (z - center))) x‖ ^ 2 := by
  let f : E → ℝ := fun z => bump (r⁻¹ • (z - center))
  let d := fderiv ℝ f x
  let M := ‖iteratedFDeriv ℝ 1 f x‖
  have hM : 0 ≤ M := norm_nonneg _
  have h (i : Fin 5) : |d (EuclideanSpace.single i 1)| ≤ M := deriv_coord_bound f x i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have hs0 := (sq_le_sq₀ (abs_nonneg _) hM).mpr h0
  have hs1 := (sq_le_sq₀ (abs_nonneg _) hM).mpr h1
  have hs2 := (sq_le_sq₀ (abs_nonneg _) hM).mpr h2
  have hs3 := (sq_le_sq₀ (abs_nonneg _) hM).mpr h3
  have hs4 := (sq_le_sq₀ (abs_nonneg _) hM).mpr h4
  simp only [sq_abs] at hs0 hs1 hs2 hs3 hs4
  have hb0 := abs_le.mp h0
  unfold gradSq
  rw [spike_gradient]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, Fin.isValue, reduceIte,
    sub_zero, add_zero, zero_add, one_mul]
  norm_num [Fin.succ, Fin.ext_iff]
  rw [← norm_iteratedFDeriv_one]
  change |(1 - 3 * d (EuclideanSpace.single 0 1)) ^ 2 +
    ((3 * d (EuclideanSpace.single 1 1)) ^ 2 +
    ((3 * d (EuclideanSpace.single 2 1)) ^ 2 +
    ((3 * d (EuclideanSpace.single 3 1)) ^ 2 +
    (3 * d (EuclideanSpace.single 4 1)) ^ 2))) - 1| ≤ 6 * M + 45 * M ^ 2
  rcases hb0 with ⟨hb0a, hb0b⟩
  apply abs_le.mpr
  constructor <;> nlinarith

theorem spike_gradient_integral_bound (r : ℝ) (hr : 0 < r) :
    (∫ x in Metric.ball (0 : E) 2, |gradSq 5 (spike r) x - 1|) ≤
      6 * r ^ 4 * (∫ x : E, ‖iteratedFDeriv ℝ 1 bump x‖) +
      45 * r ^ 3 * (∫ x : E, ‖iteratedFDeriv ℝ 1 bump x‖ ^ 2) := by
  let v : E → ℝ := fun z => bump (r⁻¹ • (z - center))
  let g : E → ℝ := fun x => 6 * ‖iteratedFDeriv ℝ 1 v x‖ + 45 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2
  have h1 : Integrable (fun x : E => 6 * ‖iteratedFDeriv ℝ 1 v x‖) :=
    (scaled_deriv_norm_integrable r hr 1).const_mul 6
  have h2 : Integrable (fun x : E => 45 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2) :=
    (scaled_deriv_sq_integrable r hr 1).const_mul 45
  have hgi : Integrable g := h1.add h2
  calc
    _ ≤ ∫ x in Metric.ball (0 : E) 2, g x := by
      refine integral_mono_of_nonneg (f := fun x => |gradSq 5 (spike r) x - 1|) (g := g) ?_ hgi.integrableOn ?_
      · exact Filter.Eventually.of_forall (by intro x; exact abs_nonneg _)
      · exact Filter.Eventually.of_forall (spike_grad_bound r)
    _ ≤ ∫ x : E, g x := setIntegral_le_integral hgi (Filter.Eventually.of_forall (by intro x; dsimp [g]; positivity))
    _ = _ := by
      dsimp [g, v]
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_bump_deriv_norm r hr 1, integral_bump_deriv_sq r hr 1]
      field_simp

noncomputable def rightCenter : E := EuclideanSpace.single 0 (5 / 8)

theorem center_norm : ‖center‖ = (1 / 2 : ℝ) := by
  norm_num [center, PiLp.norm_single]

theorem right_norm : ‖rightCenter‖ = (5 / 8 : ℝ) := by
  norm_num [rightCenter, PiLp.norm_single]

theorem centers_dist : dist rightCenter center = (1 / 8 : ℝ) := by
  have h : rightCenter - center = EuclideanSpace.single 0 (1 / 8) := by
    ext i
    fin_cases i <;> norm_num [rightCenter, center, PiLp.single_apply]
  rw [dist_eq_norm, h]
  norm_num [PiLp.norm_single]

theorem coord_near (x c : E) (δ : ℝ) (h : dist x c < δ) : |x 0 - c 0| < δ := by
  have hb := PiLp.norm_apply_le (x - c) (0 : Fin 5)
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at hb
  rw [dist_eq_norm] at h
  exact lt_of_le_of_lt hb h

theorem left_center_dist : dist (-center) center = (1 : ℝ) := by
  have h : -center - center = EuclideanSpace.single 0 (-1) := by
    ext i
    fin_cases i <;> norm_num [center, PiLp.single_apply]
  rw [dist_eq_norm, h]
  norm_num [PiLp.norm_single]

theorem test_point_data (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 64) (x y : E)
    (hx : x ∈ Metric.ball (-center) (1 / 64))
    (hy : y ∈ Metric.ball rightCenter (1 / 64)) :
    x ∈ Metric.ball (0 : E) 1 ∧ y ∈ Metric.ball (0 : E) 1 ∧
    spike r x = x 0 ∧ spike r y = y 0 ∧
    dist y center < 1 / 4 ∧ x 0 < -(7 / 16 : ℝ) ∧ y 0 > 9 / 16 := by
  have hxD : dist x (-center) < 1 / 64 := hx
  have hyD : dist y rightCenter < 1 / 64 := hy
  have hxC := coord_near x (-center) (1 / 64) hxD
  have hyC := coord_near y rightCenter (1 / 64) hyD
  have hxCoord : x 0 < -(7 / 16 : ℝ) := by
    have h := (abs_lt.mp hxC).2
    simp [center, PiLp.single_apply] at h
    linarith
  have hyCoord : y 0 > (9 / 16 : ℝ) := by
    have h := (abs_lt.mp hyC).1
    simp [rightCenter, PiLp.single_apply] at h
    linarith
  have dx : dist x center > (63 / 64 : ℝ) := by
    have h := dist_triangle (-center) x center
    rw [left_center_dist, dist_comm (-center) x] at h
    linarith
  have dy : (7 / 64 : ℝ) < dist y center ∧ dist y center < 1 / 4 := by
    have h1 := dist_triangle rightCenter y center
    have h2 := dist_triangle y rightCenter center
    rw [centers_dist, dist_comm rightCenter y] at h1
    rw [centers_dist] at h2
    constructor <;> linarith
  have hxunit : x ∈ Metric.ball (0 : E) 1 := by
    have h := dist_triangle x (-center) (0 : E)
    simp only [Metric.mem_ball] at *
    simp only [dist_zero_right, norm_neg, center_norm] at h ⊢
    linarith
  have hyunit : y ∈ Metric.ball (0 : E) 1 := by
    have h := dist_triangle y rightCenter (0 : E)
    simp only [Metric.mem_ball] at *
    simp only [dist_zero_right, right_norm] at h ⊢
    linarith
  have hxr : r ≤ ‖x - center‖ := by rw [← dist_eq_norm]; linarith
  have hyr : r ≤ ‖y - center‖ := by rw [← dist_eq_norm]; linarith [dy.1]
  exact ⟨hxunit, hyunit, spike_outside r hr x hxr, spike_outside r hr y hyr,
    dy.2, hxCoord, hyCoord⟩

theorem level_dist_near (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 64) (x y : E)
    (hx : x ∈ Metric.ball (-center) (1 / 64))
    (hy : y ∈ Metric.ball rightCenter (1 / 64)) :
    0 ≤ Metric.infDist y {z | z ∈ Metric.ball (0 : E) 2 ∧ spike r z = spike r x} ∧ Metric.infDist y {z | z ∈ Metric.ball (0 : E) 2 ∧ spike r z = spike r x} < 1 / 4 := by
  obtain ⟨hxunit, hyunit, hxval, hyval, hyc, hxc, hycval⟩ := test_point_data r hr hrsmall x y hx hy
  have hlower : spike r center ≤ spike r x := by
    rw [spike_center, hxval]
    have hxC := coord_near x (-center) (1 / 64) hx
    have h := (abs_lt.mp hxC).1
    simp [center] at h
    linarith
  have hupper : spike r x ≤ spike r y := by rw [hxval, hyval]; linarith
  obtain ⟨s, hs, hst⟩ := segment_level (spike r) (spike_smooth r).continuous center y (spike r x) hlower hupper
  let z : E := (1 - s) • center + s • y
  have hcunit : center ∈ Metric.ball (0 : E) 1 := by norm_num [Metric.mem_ball, dist_zero_right, center_norm]
  have hzunit : z ∈ Metric.ball (0 : E) 1 := by
    have h := (convex_ball (0 : E) 1).add_smul_sub_mem hcunit hyunit hs
    convert h using 1 <;> dsimp [z] <;> module
  have hz2 : z ∈ Metric.ball (0 : E) 2 := Metric.ball_subset_ball (by norm_num) hzunit
  have hzd : dist z y ≤ dist center y := by
    have h := dist_lineMap_right (𝕜 := ℝ) center y s
    rw [AffineMap.lineMap_apply_module] at h
    change dist z y = _ at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1-s)] at h
    rw [h]
    have hh : 0 ≤ dist center y := dist_nonneg
    nlinarith [hs.1]
  have hle : Metric.infDist y {w : E | w ∈ Metric.ball 0 2 ∧ spike r w = spike r x} ≤ dist y z :=
    Metric.infDist_le_dist_of_mem ⟨hz2, hst⟩
  constructor
  · exact Metric.infDist_nonneg
  · have hcy : dist center y < (1 / 4 : ℝ) := by simpa [dist_comm] using hyc
    rw [dist_comm] at hle
    linarith


def testBox : Set (E × E) := Metric.ball (-center) (1 / 64) ×ˢ Metric.ball rightCenter (1 / 64)

theorem testBox_pos : 0 < volume testBox := by
  apply (Metric.isOpen_ball.prod Metric.isOpen_ball).measure_pos (volume : Measure (E × E))
  exact ⟨(-center, rightCenter), by simp [testBox]⟩

theorem testBox_bad (r ε : ℝ) (hr : 0 < r) (hrs : r < 1 / 64) (he : ε ≤ 1 / 4) :
    testBox ⊆ {p : E × E | p.1 ∈ Metric.ball 0 1 ∧ p.2 ∈ Metric.ball 0 1 ∧
      abs (abs (spike r p.2 - spike r p.1) - Metric.infDist p.2 {z | z ∈ Metric.ball (0 : E) 2 ∧ spike r z = spike r p.1}) > ε} := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨hxunit, hyunit, hxval, hyval, hyc, hxc, hycval⟩ := test_point_data r hr hrs x y hx hy
  obtain ⟨hd0, hd⟩ := level_dist_near r hr hrs x y hx hy
  refine ⟨hxunit, hyunit, ?_⟩
  have hval : 1 < spike r y - spike r x := by rw [hxval, hyval]; linarith
  have hlow := le_abs_self (abs (spike r y - spike r x) - Metric.infDist y {z | z ∈ Metric.ball (0 : E) 2 ∧ spike r z = spike r x})
  have hlow2 := le_abs_self (spike r y - spike r x)
  linarith

theorem choose_epsilon : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ENNReal.ofReal ε < volume testBox := by
  let t : ℝ≥0∞ := min (volume testBox) 1
  have htpos : 0 < t := lt_min testBox_pos (by norm_num)
  have htfin : t ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have htReal : 0 < t.toReal := ENNReal.toReal_pos (ne_of_gt htpos) htfin
  let ε : ℝ := min (1 / 4) (t.toReal / 2)
  have he : 0 < ε := lt_min (by norm_num) (half_pos htReal)
  have he1 : ε ≤ 1 / 4 := min_le_left _ _
  have he2 : ε < t.toReal := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have he3 : ENNReal.ofReal ε < t := by
    rw [← ENNReal.ofReal_toReal htfin]
    exact (ENNReal.ofReal_lt_ofReal_iff htReal).mpr he2
  exact ⟨ε, he, he1, lt_of_lt_of_le he3 (min_le_left _ _)⟩

theorem choose_spike (η : ℝ) (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ r < 1 / 64 ∧
    (∫ x in Metric.ball (0 : E) 2, |gradSq 5 (spike r) x - 1|) ≤ η ∧
    (∫ x in Metric.ball (0 : E) 2, hessSq 5 (spike r) x) ≤ η := by
  let C₁ : ℝ := ∫ x : E, ‖iteratedFDeriv ℝ 1 bump x‖
  let C₂ : ℝ := ∫ x : E, ‖iteratedFDeriv ℝ 1 bump x‖ ^ 2
  let C₃ : ℝ := ∫ x : E, ‖iteratedFDeriv ℝ 2 bump x‖ ^ 2
  let F : ℝ → ℝ := fun r => 6 * r ^ 4 * C₁ + 45 * r ^ 3 * C₂
  let G : ℝ → ℝ := fun r => 225 * r * C₃
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨δ₁, hδ₁, hFδ⟩ := (Metric.continuousAt_iff.mp hF.continuousAt) η hη
  obtain ⟨δ₂, hδ₂, hGδ⟩ := (Metric.continuousAt_iff.mp hG.continuousAt) η hη
  let r := min δ₁ (min δ₂ (1 / 64)) / 2
  have hm : 0 < min δ₁ (min δ₂ (1 / 64)) := lt_min hδ₁ (lt_min hδ₂ (by norm_num))
  have hr : 0 < r := half_pos hm
  have hr₁ : r < δ₁ := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hr₂ : r < δ₂ := lt_of_lt_of_le (half_lt_self hm) ((min_le_right _ _).trans (min_le_left _ _))
  have hrs : r < 1 / 64 := lt_of_lt_of_le (half_lt_self hm) ((min_le_right _ _).trans (min_le_right _ _))
  have hrf : dist r 0 < δ₁ := by simpa [Real.dist_eq, abs_of_pos hr] using hr₁
  have hrg : dist r 0 < δ₂ := by simpa [Real.dist_eq, abs_of_pos hr] using hr₂
  have hFl : F r < η := by
    have h := hFδ hrf
    have h0 : F 0 = 0 := by simp [F]
    rw [Real.dist_eq, h0, sub_zero] at h
    exact (abs_lt.mp h).2
  have hGl : G r < η := by
    have h := hGδ hrg
    have h0 : G 0 = 0 := by simp [G]
    rw [Real.dist_eq, h0, sub_zero] at h
    exact (abs_lt.mp h).2
  refine ⟨r, hr, hrs, ?_, ?_⟩
  · exact (spike_gradient_integral_bound r hr).trans hFl.le
  · exact (spike_hessian_integral_bound r hr).trans hGl.le

theorem spike_integrable (r : ℝ) :
    IntegrableOn (fun x : E => |gradSq 5 (spike r) x - 1|) (Metric.ball 0 2) ∧
    IntegrableOn (hessSq 5 (spike r)) (Metric.ball 0 2) := by
  have hd : Continuous (fderiv ℝ (spike r)) :=
    (spike_smooth r).continuous_fderiv (by norm_num)
  have hh : Continuous (iteratedFDeriv ℝ 2 (spike r)) :=
    (spike_smooth r).continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hg : Continuous (fun x : E => |gradSq 5 (spike r) x - 1|) := by
    unfold gradSq
    fun_prop
  have hhc : Continuous (hessSq 5 (spike r)) := by
    unfold hessSq
    fun_prop
  have hb : Metric.ball (0 : E) 2 ⊆ Metric.closedBall 0 2 := Metric.ball_subset_closedBall
  exact ⟨((hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set hb),
    ((hhc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set hb)⟩


end OMA.S_mo_233882

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233882.main) := by
  open OMA.S_mo_233882 in
  intro h
  obtain ⟨ε, hε, hεsmall, hεvol⟩ := choose_epsilon
  obtain ⟨η, hη, hclaim⟩ := h 5 ε hε
  obtain ⟨r, hr, hrs, hg, hh⟩ := choose_spike η hη
  obtain ⟨hgi, hhi⟩ := spike_integrable r
  have hbad := hclaim (spike r) (spike_smooth r).contDiffOn hgi hhi hg hh
  have hbox := measure_mono (μ := (volume : Measure (E × E))) (testBox_bad r ε hr hrs hεsmall)
  exact (not_lt_of_ge (le_trans hbox hbad.le)) hεvol
