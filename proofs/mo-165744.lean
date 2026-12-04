import OMAStatements.S_mo_165744

namespace OMA.X_mo_165744

open OMA.S_mo_165744 MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev coord (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) i

noncomputable def smoothNorm (ε : ℝ) (x : Plane) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
noncomputable def first (ε : ℝ) (i : Fin 2) (x : Plane) : ℝ := x i / smoothNorm ε x
noncomputable def second (ε : ℝ) (i j : Fin 2) (x : Plane) : ℝ :=
  (if i = j then 1 else 0) / smoothNorm ε x -
    x i * x j / smoothNorm ε x ^ 3

private theorem smoothNorm_zero (x : Plane) : smoothNorm 0 x = ‖x‖ := by
  unfold smoothNorm
  rw [add_zero, Real.sqrt_sq (norm_nonneg _)]

private theorem smoothNorm_lower {ε : ℝ} (hε : 0 ≤ ε) (x : Plane) : ‖x‖ ≤ smoothNorm ε x := by
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

private theorem smoothNorm_pos {ε : ℝ} (hε : 0 < ε) (x : Plane) : 0 < smoothNorm ε x := by
  unfold smoothNorm
  positivity

private theorem smoothNorm_cont (ε : ℝ) : Continuous (smoothNorm ε) := by
  unfold smoothNorm
  fun_prop

private theorem smoothNorm_deriv {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    HasFDerivAt (smoothNorm ε) ((smoothNorm ε x)⁻¹ • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun a : Plane => ‖a‖ ^ 2 + ε) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa only [two_smul, two_nsmul] using
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε
  have hh := h.sqrt (show (‖x‖ ^ 2 + ε) ≠ 0 by positivity)
  have hm : ((1 / (2 * smoothNorm ε x)) : ℝ) • (2 : ℝ) • (innerSL ℝ x) =
      (smoothNorm ε x)⁻¹ • (innerSL ℝ x) := by
    rw [smul_smul]
    congr 1
    field_simp [(smoothNorm_pos hε x).ne']
  rw [← hm]
  exact hh

private theorem first_eq {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : Plane) :
    fderiv ℝ (smoothNorm ε) x (e i) = first ε i x := by
  rw [(smoothNorm_deriv hε x).fderiv]
  simp [first, e, innerSL_apply_apply, EuclideanSpace.inner_single_right, div_eq_mul_inv,
    mul_comm]

private theorem first_deriv {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : Plane) :
    HasFDerivAt (first ε i)
      ((smoothNorm ε x)⁻¹ • coord i -
        (x i / smoothNorm ε x ^ 3) • innerSL ℝ x) x := by
  have hu := smoothNorm_deriv hε x
  have hi : HasFDerivAt (fun a : Plane => a i) (coord i) x :=
    (coord i : Plane →L[ℝ] ℝ).hasFDerivAt
  have hd := (hasDerivAt_inv (smoothNorm_pos hε x).ne').comp_hasFDerivAt x hu
  have hg := hi.mul hd
  have hf : (fun a : Plane => a i) * ((fun y : ℝ => y⁻¹) ∘ smoothNorm ε) = first ε i := by
    funext a
    exact (div_eq_mul_inv _ _).symm
  have he : x i • (-(smoothNorm ε x ^ 2)⁻¹) • (smoothNorm ε x)⁻¹ • innerSL ℝ x +
      (smoothNorm ε x)⁻¹ • coord i =
        (smoothNorm ε x)⁻¹ • coord i -
          (x i / smoothNorm ε x ^ 3) • innerSL ℝ x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
    field_simp [(smoothNorm_pos hε x).ne']
    ring
  rw [hf] at hg
  change HasFDerivAt (first ε i) _ x
  exact he ▸ hg

private theorem second_eq {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) (x : Plane) :
    fderiv ℝ (first ε i) x (e j) = second ε i j x := by
  rw [(first_deriv hε i x).fderiv]
  simp only [second, e, smul_apply, sub_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  ring

private theorem first_cont {ε : ℝ} (hε : 0 < ε) (i : Fin 2) : Continuous (first ε i) :=
  continuous_iff_continuousAt.2 fun x => (first_deriv hε i x).continuousAt

private theorem second_cont {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) : Continuous (second ε i j) := by
  unfold second
  have hc (i : Fin 2) : Continuous (fun a : Plane => a i) :=
    (coord i : Plane →L[ℝ] ℝ).continuous
  exact (continuous_const.div (smoothNorm_cont ε) (fun x => (smoothNorm_pos hε x).ne')).sub
    (((hc i).mul (hc j)).div ((smoothNorm_cont ε).pow 3)
      (fun x => pow_ne_zero _ (smoothNorm_pos hε x).ne'))

private theorem second_meas (ε : ℝ) (i j : Fin 2) : Measurable (second ε i j) := by
  unfold second
  have hc (i : Fin 2) : Measurable (fun a : Plane => a i) :=
    (coord i : Plane →L[ℝ] ℝ).continuous.measurable
  exact (measurable_const.div (smoothNorm_cont ε).measurable).sub
    (((hc i).mul (hc j)).div ((smoothNorm_cont ε).measurable.pow_const 3))

noncomputable def major (x : Plane) : ℝ := 2 / ‖x‖

private theorem second_bound {ε : ℝ} (hε : 0 ≤ ε) (i j : Fin 2) (x : Plane) (hx : x ≠ 0) :
    ‖second ε i j x‖ ≤ major x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle := smoothNorm_lower hε x
  have hpos : 0 < smoothNorm ε x := hx'.trans_le hle
  have hb (i : Fin 2) : |x i| ≤ smoothNorm ε x :=
    (PiLp.norm_apply_le x i).trans hle
  have h₁ : |(if i = j then (1 : ℝ) else 0) / smoothNorm ε x| ≤ 1 / ‖x‖ := by
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_div_of_nonneg_right ?_ hpos.le).trans (one_div_le_one_div_of_le hx' hle)
    split <;> norm_num
  have h₂ : |x i * x j / smoothNorm ε x ^ 3| ≤ 1 / ‖x‖ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hpos _)]
    calc
      _ ≤ smoothNorm ε x ^ 2 / smoothNorm ε x ^ 3 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hpos.le _)
        rw [pow_two]
        exact mul_le_mul (hb i) (hb j) (abs_nonneg _) hpos.le
      _ = 1 / smoothNorm ε x := by
        field_simp [hpos.ne']
      _ ≤ 1 / ‖x‖ := one_div_le_one_div_of_le hx' hle
  have ha := abs_add_le ((if i = j then (1 : ℝ) else 0) / smoothNorm ε x)
    (-(x i * x j / smoothNorm ε x ^ 3))
  rw [← sub_eq_add_neg, abs_neg] at ha
  exact ha.trans ((add_le_add h₁ h₂).trans_eq (by unfold major; ring))

private theorem zero_ae : ∀ᵐ x ∂(volume : Measure Plane), x ≠ 0 := by
  rw [ae_iff]
  simp

private theorem major_integrable : LocallyIntegrable major (volume : Measure Plane) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 2) (α := 1) ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · apply Eventually.of_forall
    intro x
    simp [major, Real.rpow_neg_one, div_eq_mul_inv]
  · exact (measurable_const.div continuous_norm.measurable).aestronglyMeasurable

private theorem second_integrable (i j : Fin 2) :
    LocallyIntegrable (second 0 i j) (volume : Measure Plane) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 2) (α := 1) ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · filter_upwards [zero_ae] with x hx
    simpa [major, Real.rpow_neg_one, div_eq_mul_inv] using second_bound le_rfl i j x hx
  · exact (second_meas 0 i j).aestronglyMeasurable


noncomputable def smoothing (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹

private theorem smoothing_pos (n : ℕ) : 0 < smoothing n := by unfold smoothing; positivity

private theorem smoothing_le (n : ℕ) : smoothing n ≤ 1 := by
  unfold smoothing
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private theorem smoothing_limit : Tendsto smoothing atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

private theorem norm_limit (x : Plane) :
    Tendsto (fun n => smoothNorm (smoothing n) x) atTop (𝓝 ‖x‖) := by
  have ht : Tendsto (fun n => ‖x‖ ^ 2 + smoothing n) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ‖x‖ ^ 2)).add smoothing_limit
  have hs : Tendsto Real.sqrt (𝓝 (‖x‖ ^ 2)) (𝓝 (Real.sqrt (‖x‖ ^ 2))) :=
    Real.continuous_sqrt.continuousAt
  have hh := hs.comp ht
  rw [Real.sqrt_sq (norm_nonneg x)] at hh
  exact hh

private theorem second_limit (i j : Fin 2) (x : Plane) (hx : x ≠ 0) :
    Tendsto (fun n => second (smoothing n) i j x) atTop (𝓝 (second 0 i j x)) := by
  have hn := norm_limit x
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simpa only [second, smoothNorm_zero, Pi.div_apply, Pi.pow_apply] using
    (tendsto_const_nhds.div hn hne).sub
      (tendsto_const_nhds.div (hn.pow 3) (pow_ne_zero _ hne))

private theorem smoothNorm_upper {ε : ℝ} (hε : ε ≤ 1) (x : Plane) :
    smoothNorm ε x ≤ ‖x‖ + 1 := by
  calc
    _ ≤ Real.sqrt ((‖x‖ + 1) ^ 2) := Real.sqrt_le_sqrt (by
      nlinarith [norm_nonneg x])
    _ = ‖x‖ + 1 := Real.sqrt_sq (by positivity)

private theorem integrable_mul_compact {f g : Plane → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume :=
  (hf.mul hg).integrable_of_hasCompactSupport hcg.mul_left

private theorem smooth_partial {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (e i)) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hφ.fderiv_right (by simp))

private theorem smooth_integration {ε : ℝ} (hε : 0 < ε) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i j : Fin 2) :
    ∫ x, smoothNorm ε x * d2 φ i j x = ∫ x, second ε j i x * φ x := by
  let g := fun x : Plane => fderiv ℝ φ x (e i)
  have hg : ContDiff ℝ ∞ g := smooth_partial hφ i
  have hgc : HasCompactSupport g := hφc.fderiv_apply (𝕜 := ℝ) _
  have hdc : HasCompactSupport (d2 φ i j) := hgc.fderiv_apply (𝕜 := ℝ) _
  have hd : Continuous (d2 φ i j) := (smooth_partial hg j).continuous
  have ha := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := smoothNorm ε) (g := g) (v := e j)
    (by simpa only [first_eq hε] using integrable_mul_compact (first_cont hε j) hg.continuous hgc)
    (integrable_mul_compact (smoothNorm_cont ε) hd hdc)
    (integrable_mul_compact (smoothNorm_cont ε) hg.continuous hgc)
    (fun x _ => (smoothNorm_deriv hε x).differentiableAt)
    (fun x _ => hg.differentiable (by simp) x)
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := first ε j) (g := φ) (v := e i)
    (by simpa only [second_eq hε] using integrable_mul_compact (second_cont hε j i) hφ.continuous hφc)
    (integrable_mul_compact (first_cont hε j) hg.continuous hgc)
    (integrable_mul_compact (first_cont hε j) hφ.continuous hφc)
    (fun x _ => (first_deriv hε j x).differentiableAt)
    (fun x _ => hφ.differentiable (by simp) x)
  simp only [first_eq hε] at ha
  simp only [second_eq hε] at hb
  change (∫ x, first ε j x * g x) = _ at hb
  change (∫ x, smoothNorm ε x * d2 φ i j x) = _ at ha
  rw [ha, hb, neg_neg]

private theorem weak_hessian (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (i j : Fin 2) :
    ∫ x, ‖x‖ * d2 φ i j x = ∫ x, second 0 j i x * φ x := by
  have hd : Continuous (d2 φ i j) := (smooth_partial (smooth_partial hφ i) j).continuous
  have hdc : HasCompactSupport (d2 φ i j) :=
    (hφc.fderiv_apply (𝕜 := ℝ) (e i)).fderiv_apply (𝕜 := ℝ) (e j)
  have hl : Tendsto (fun n => ∫ x, smoothNorm (smoothing n) x * d2 φ i j x) atTop
      (𝓝 (∫ x, ‖x‖ * d2 φ i j x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : Plane => (‖x‖ + 1) * |d2 φ i j x|)
    · intro n
      exact ((smoothNorm_cont _).mul hd).aestronglyMeasurable
    · exact integrable_mul_compact (continuous_norm.add continuous_const) hd.abs
        (by simpa only [Real.norm_eq_abs] using hdc.norm)
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothNorm_pos (smoothing_pos n) x).le]
      exact mul_le_mul_of_nonneg_right (smoothNorm_upper (smoothing_le n) x) (abs_nonneg _)
    · exact Eventually.of_forall fun x => (norm_limit x).mul tendsto_const_nhds
  have hr : Tendsto (fun n => ∫ x, second (smoothing n) j i x * φ x) atTop
      (𝓝 (∫ x, second 0 j i x * φ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : Plane => major x * |φ x|)
    · intro n
      exact ((second_cont (smoothing_pos n) j i).mul hφ.continuous).aestronglyMeasurable
    · exact major_integrable.integrable_smul_right_of_hasCompactSupport hφ.continuous.abs
        (by simpa only [Real.norm_eq_abs] using hφc.norm)
    · intro n
      filter_upwards [zero_ae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (second_bound (smoothing_pos n).le j i x hx) (abs_nonneg _)
    · filter_upwards [zero_ae] with x hx
      exact (second_limit j i x hx).mul tendsto_const_nhds
  exact tendsto_nhds_unique hl (hr.congr fun n => (smooth_integration (smoothing_pos n) φ hφ hφc i j).symm)

end OMA.X_mo_165744

open OMA.X_mo_165744 MeasureTheory Set
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  intro h
  have hc : ContDiffOn ℝ 1 (fun x : Plane => ‖x‖) univ :=
    h 2 univ (fun x => ‖x‖) isOpen_univ (convex_univ : Convex ℝ (univ : Set Plane))
      (convexOn_norm convex_univ) (by
        intro i j
        refine ⟨second 0 j i, (second_integrable j i).locallyIntegrableOn _, ?_⟩
        intro φ hφ hφc _
        simpa [Measure.restrict_univ] using weak_hessian φ hφ hφc i j)
  exact not_differentiableAt_norm_zero Plane
    ((contDiffOn_univ.mp hc).differentiable (by decide) 0)
