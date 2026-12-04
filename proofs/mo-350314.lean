import OMAStatements.S_mo_350314

open MeasureTheory OMA.S_mo_350314

namespace OMA.X_mo_350314

variable {n : ℕ}

theorem dbound (f : Vector n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x y : Vector n) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => hM z)
    (Set.mem_univ x) (Set.mem_univ y)

theorem taylor (f : Vector n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Vector n) :
    |f x - f 0 - fderiv ℝ f 0 x| ≤ M * ‖x‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  set g : Vector n → ℝ := fun y => f y - fderiv ℝ f 0 y with hg
  have hgd : ∀ y, HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f 0) y := fun y =>
    (hdf y).hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt
  have hbound : ∀ y ∈ Metric.closedBall (0 : Vector n) ‖x‖, ‖fderiv ℝ g y‖ ≤ M * ‖x‖ := by
    intro y hy
    rw [(hgd y).fderiv]
    have := dbound f M hf hM 0 y
    rw [sub_zero] at this
    have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hM 0)
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact this.trans (mul_le_mul_of_nonneg_left hy hM0)
  have := (convex_closedBall (0 : Vector n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hgd y).differentiableAt) hbound (Metric.mem_closedBall_self (norm_nonneg x))
    (by rw [Metric.mem_closedBall, dist_zero_right])
  simp only [hg, sub_zero, map_zero, Real.norm_eq_abs] at this
  rw [pow_two, ← mul_assoc, sub_right_comm]; exact this

theorem lyap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (h1 : Integrable X μ)
    (h2 : Integrable (fun ω => X ω ^ 2) μ) (h3 : Integrable (fun ω => X ω ^ 3) μ) :
    (∫ ω, X ω ∂μ) * (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, X ω ^ 3 ∂μ := by
  set c := ∫ ω, X ω ∂μ with hc
  have hc0 : 0 ≤ c := integral_nonneg hX
  have key : 0 ≤ ∫ ω, (X ω - c) * (X ω ^ 2 - c ^ 2) ∂μ := by
    refine integral_nonneg fun ω => ?_
    have : (X ω - c) * (X ω ^ 2 - c ^ 2) = (X ω - c) ^ 2 * (X ω + c) := by ring
    rw [this]; have := hX ω; positivity
  have e : (fun ω => (X ω - c) * (X ω ^ 2 - c ^ 2)) =
      fun ω => ((X ω ^ 3 - c * X ω ^ 2) - c ^ 2 * X ω) + c ^ 3 := by
    funext ω; ring
  have hA : Integrable (fun ω => X ω ^ 3 - c * X ω ^ 2) μ := h3.sub (h2.const_mul c)
  have hB : Integrable (fun ω => c ^ 2 * X ω) μ := h1.const_mul _
  have hC : Integrable (fun ω => c * X ω ^ 2) μ := h2.const_mul _
  have hAB : Integrable (fun ω => (X ω ^ 3 - c * X ω ^ 2) - c ^ 2 * X ω) μ := hA.sub hB
  rw [e, integral_add hAB (integrable_const _), integral_sub hA hB, integral_sub h3 hC,
    integral_const_mul, integral_const_mul, ← hc, integral_const] at key
  simp at key
  nlinarith

end OMA.X_mo_350314

open OMA.X_mo_350314 in
theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hmean hf hM i
  set D := fderiv ℝ f with hD
  set v : Vector n := ∫ s, (Z s i) • Z s ∂μ with hv
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hM 0)
  have hm : AEStronglyMeasurable Z μ := hZ.1
  have h3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := by
    have hZ' : MemLp Z ((3 : ℕ) : ENNReal) μ := by exact_mod_cast hZ
    exact hZ'.integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := integrable_norm_pow_of_le hm (by norm_num) h3
  have h1 : Integrable (fun ω => ‖Z ω‖) μ := by
    simpa using integrable_norm_pow_of_le hm (p := 1) (by norm_num) h3
  have hZint : Integrable Z μ := (integrable_norm_iff hm).mp h1
  have hci : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i
  let P : Vector n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hZi : Integrable (fun ω => Z ω i) μ := by
    have := P.integrable_comp hZint
    simpa [P] using this
  have hZZm : AEStronglyMeasurable (fun ω => (Z ω i) • Z ω) μ := hZi.1.smul hm
  have hZZ : Integrable (fun ω => (Z ω i) • Z ω) μ := by
    refine h2.mono' hZZm (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hci ω) (norm_nonneg _)
  have hfc : Continuous f := hf.continuous
  have hDc : Continuous D := hf.continuous_fderiv (by norm_num)
  have hR : Integrable (fun ω => Z ω i * (f (Z ω) - f 0 - D 0 (Z ω))) μ := by
    refine (h3.const_mul M).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact hZi.1.mul (((hfc.comp_aestronglyMeasurable hm).sub aestronglyMeasurable_const).sub
        ((D 0).continuous.comp_aestronglyMeasurable hm))
    · rw [Real.norm_eq_abs, abs_mul]
      calc |Z ω i| * |f (Z ω) - f 0 - D 0 (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
            mul_le_mul (hci ω) (taylor f M hf hM (Z ω)) (abs_nonneg _) (norm_nonneg _)
        _ = M * ‖Z ω‖ ^ 3 := by ring
  have hSb : ∀ ω, ‖(D (Z ω) - D 0) v‖ ≤ M * ‖v‖ * ‖Z ω‖ := fun ω => by
    have h := dbound f M hf hM 0 (Z ω)
    rw [sub_zero] at h
    calc ‖(D (Z ω) - D 0) v‖ ≤ ‖D (Z ω) - D 0‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖Z ω‖) * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = M * ‖v‖ * ‖Z ω‖ := by ring
  have hS : Integrable (fun ω => (D (Z ω) - D 0) v) μ := by
    refine (h1.const_mul (M * ‖v‖)).mono' ?_ (ae_of_all _ fun ω => hSb ω)
    exact (((hDc.sub continuous_const).clm_apply continuous_const).comp_aestronglyMeasurable hm)
  have hZi0 : ∫ ω, Z ω i ∂μ = 0 := by
    have := P.integral_comp_comm hZint
    simp only [P, EuclideanSpace.proj, PiLp.proj_apply] at this
    rw [this, hmean]; simp
  have eA : (fun ω => Z ω i * f (Z ω)) = fun ω =>
      (Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) + Z ω i * f 0) + D 0 ((Z ω i) • Z ω) := by
    funext ω; rw [map_smul, smul_eq_mul]; ring
  have eB : (fun ω => D (Z ω) v) = fun ω => (D (Z ω) - D 0) v + D 0 v := by
    funext ω; simp
  have hint1 : ∫ ω, Z ω i * f (Z ω) ∂μ = (∫ ω, Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) ∂μ) + D 0 v := by
    have hT1 : Integrable (fun ω => Z ω i * f 0) μ := hZi.mul_const _
    have hRT : Integrable (fun ω => Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) + Z ω i * f 0) μ :=
      hR.add hT1
    have hT2 : Integrable (fun ω => D 0 ((Z ω i) • Z ω)) μ := (D 0).integrable_comp hZZ
    rw [eA, integral_add hRT hT2, integral_add hR hT1, integral_mul_const, hZi0,
      (D 0).integral_comp_comm hZZ]
    simp [hv]
  have hint2 : ∫ ω, D (Z ω) v ∂μ = (∫ ω, (D (Z ω) - D 0) v ∂μ) + D 0 v := by
    rw [eB, integral_add hS (integrable_const _), integral_const]; simp
  have hbR : |∫ ω, Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h3.const_mul M) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z ω i| * |f (Z ω) - f 0 - D 0 (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
          mul_le_mul (hci ω) (taylor f M hf hM (Z ω)) (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hv2 : ‖v‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
    refine norm_integral_le_of_norm_le h2 (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hci ω) (norm_nonneg _)
  have hbS : |∫ ω, (D (Z ω) - D 0) v ∂μ| ≤ M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (h1.const_mul _) (ae_of_all _ fun ω => hSb ω)
  have hly := lyap μ (fun ω => ‖Z ω‖) (fun ω => norm_nonneg _) h1 h2 h3
  have hE1 : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg _
  have hS2 : M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    have : ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
      calc ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * ∫ ω, ‖Z ω‖ ∂μ :=
            mul_le_mul_of_nonneg_right hv2 hE1
        _ ≤ _ := by rw [mul_comm]; exact hly
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hM0
  rw [hint1, hint2, add_sub_add_right_eq_sub]
  calc |(∫ ω, Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) ∂μ) - ∫ ω, (D (Z ω) - D 0) v ∂μ|
      ≤ |∫ ω, Z ω i * (f (Z ω) - f 0 - D 0 (Z ω)) ∂μ| + |∫ ω, (D (Z ω) - D 0) v ∂μ| :=
        abs_sub _ _
    _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ + M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := add_le_add hbR (hbS.trans hS2)
    _ = 2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by ring
