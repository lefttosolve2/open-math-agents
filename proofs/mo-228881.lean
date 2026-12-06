import OMAStatements.S_mo_228881

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace OMA.S_mo_228881_Proof

private lemma part1 (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun α : ℝ => OMA.S_mo_228881.s α t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  have hinv : Tendsto (fun α : ℝ => α⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  split_ifs with hpos
  · have hdiv : Tendsto (fun α : ℝ => t / α) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hpos hinv
    exact (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp hdiv
  · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
    have hdiv : Tendsto (fun α : ℝ => t / α) (𝓝[>] (0 : ℝ)) atBot := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg hneg hinv
    exact (tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hdiv

private lemma gaussianReal_Iic_eq_ofReal_Phi (c : ℝ) (hc : 0 < c) (y : ℝ) :
    gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ (Iic y) =
      ENNReal.ofReal (OMA.S_mo_228881.Φ (y / c)) := by
  have hmap : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) c
    rw [mul_zero, mul_one] at h
    exact h
  rw [← hmap, Measure.map_apply (measurable_const_mul c) measurableSet_Iic]
  have hpre : (c * ·) ⁻¹' Iic y = Iic (y / c) := by
    ext z
    simp [le_div_iff₀' hc]
  rw [hpre, OMA.S_mo_228881.Φ, ofReal_cdf]

private lemma part2 (x : ℝ) {α : ℝ} (hα : 0 < α) :
    (∫ t : ℝ, OMA.S_mo_228881.s α (t - x) * Real.exp (-(t ^ 2) / 2)) =
      Real.sqrt (2 * Real.pi) * OMA.S_mo_228881.Φ (-x / Real.sqrt (α ^ 2 + 1)) := by
  set vα : ℝ≥0 := ⟨α ^ 2, sq_nonneg α⟩
  set c : ℝ := Real.sqrt (α ^ 2 + 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = α ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hv_eq : (1 : ℝ≥0) + vα = ⟨c ^ 2, sq_nonneg c⟩ := by
    ext
    change (1 : ℝ) + α ^ 2 = c ^ 2
    linarith
  have hconv :
      (gaussianReal 0 1) ∗ (gaussianReal 0 vα) = gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
    rw [gaussianReal_conv_gaussianReal, add_zero, hv_eq]
  have hmeas_E : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ -x} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hconv_apply :
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ (Iic (-x)) =
        ∫⁻ t : ℝ, gaussianReal 0 vα (Iic (-x - t)) ∂(gaussianReal 0 1) := by
    rw [← hconv, Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
    have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Iic (-x) = {p : ℝ × ℝ | p.1 + p.2 ≤ -x} := rfl
    rw [hpre, Measure.prod_apply hmeas_E]
    refine lintegral_congr fun t => ?_
    congr 1
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
    constructor <;> intro h <;> linarith
  have hneg_lint :
      ∫⁻ t : ℝ, gaussianReal 0 vα (Iic (-x - t)) ∂(gaussianReal 0 1) =
        ∫⁻ t : ℝ, gaussianReal 0 vα (Iic (t - x)) ∂(gaussianReal 0 1) := by
    have hmap_neg : (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hf_meas : Measurable (fun t : ℝ => gaussianReal 0 vα (Iic (-x - t))) := by
      have h1 : ∀ t : ℝ, gaussianReal 0 vα (Iic (-x - t)) =
          ENNReal.ofReal (OMA.S_mo_228881.Φ ((-x - t) / α)) := fun t =>
        gaussianReal_Iic_eq_ofReal_Phi α hα (-x - t)
      simp_rw [h1]
      exact (Monotone.measurable (monotone_cdf (μ := gaussianReal 0 1))).comp
        ((measurable_const.sub measurable_id).div_const α) |>.ennreal_ofReal
    conv_lhs => rw [← hmap_neg]
    rw [lintegral_map hf_meas measurable_neg]
    refine lintegral_congr fun t => ?_
    congr 1
    ext y
    simp only [mem_Iic]
    constructor <;> intro h <;> linarith
  have hlint_eq :
      ENNReal.ofReal (OMA.S_mo_228881.Φ (-x / c)) =
        ∫⁻ t : ℝ, ENNReal.ofReal (OMA.S_mo_228881.s α (t - x)) ∂(gaussianReal 0 1) := by
    rw [← gaussianReal_Iic_eq_ofReal_Phi c hc_pos (-x), hconv_apply, hneg_lint]
    refine lintegral_congr fun t => ?_
    exact gaussianReal_Iic_eq_ofReal_Phi α hα (t - x)
  have hs_meas : Measurable (fun t : ℝ => OMA.S_mo_228881.s α (t - x)) :=
    (Monotone.measurable (monotone_cdf (μ := gaussianReal 0 1))).comp
      ((measurable_id.sub measurable_const).div_const α)
  have hs_nonneg : ∀ t : ℝ, 0 ≤ OMA.S_mo_228881.s α (t - x) := fun t =>
    cdf_nonneg (μ := gaussianReal 0 1) ((t - x) / α)
  have hs_int : Integrable (fun t : ℝ => OMA.S_mo_228881.s α (t - x)) (gaussianReal 0 1) := by
    refine Integrable.of_bound hs_meas.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hs_nonneg t)]
    exact cdf_le_one (μ := gaussianReal 0 1) ((t - x) / α)
  have hboch :
      ∫ t : ℝ, OMA.S_mo_228881.s α (t - x) ∂(gaussianReal 0 1) =
        OMA.S_mo_228881.Φ (-x / c) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hs_int (ae_of_all _ hs_nonneg)
    rw [← hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg hs_nonneg)
      (cdf_nonneg (μ := gaussianReal 0 1) (-x / c))).mp h1
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at hboch
  have hpdf : ∀ t : ℝ,
      gaussianPDFReal 0 1 t • OMA.S_mo_228881.s α (t - x) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (OMA.S_mo_228881.s α (t - x) * Real.exp (-(t ^ 2) / 2)) := by
    intro t
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    ring
  simp_rw [hpdf] at hboch
  rw [integral_const_mul] at hboch
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hmul := congrArg (Real.sqrt (2 * Real.pi) * ·) hboch
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul] at hmul
  exact hmul

end OMA.S_mo_228881_Proof

theorem OMA.solution : type_of% @OMA.S_mo_228881.main :=
  ⟨OMA.S_mo_228881_Proof.part1, fun x {_} hα => OMA.S_mo_228881_Proof.part2 x hα⟩
