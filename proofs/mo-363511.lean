import OMAStatements.S_mo_363511

namespace OMA.P_mo_363511

open OMA.S_mo_363511 Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

private lemma differenceKernel_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ≥0) :
    0 ≤ differenceKernel t s := by
  dsimp only [differenceKernel]
  refine div_nonneg ?_ ht.le
  have h : -t * (s : ℝ) ≤ 0 := by nlinarith [s.2]
  linarith [Real.exp_le_one_iff.mpr h]

private lemma differenceKernel_le_self {t : ℝ} (ht : 0 < t) (s : ℝ≥0) :
    differenceKernel t s ≤ (s : ℝ) := by
  dsimp only [differenceKernel]
  rw [div_le_iff₀ ht]
  have h := Real.add_one_le_exp (-t * (s : ℝ))
  linarith

private lemma tendsto_differenceKernel (s : ℝ≥0) :
    Tendsto (fun t : ℝ => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s : ℝ))) (s : ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * (s : ℝ)) (-(s : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (s : ℝ)
    have h2 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s : ℝ)))
        (0 - Real.exp (-0 * (s : ℝ)) * -(s : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h2
    exact h3.congr_deriv (by simp)
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [differenceKernel]
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
    div_eq_inv_mul]

theorem solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB_sq hdom
  have hB_int : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hB_sq)
      measurable_subtype_coe.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    change |(s : ℝ)| ≤ 1 + (s : ℝ) ^ 2
    rw [abs_of_nonneg (NNReal.coe_nonneg s)]
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hB_nn : 0 ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μB := integral_nonneg fun s => s.2
  have hdk_meas : ∀ t : ℝ, Measurable (differenceKernel t) := fun t => by
    unfold differenceKernel
    exact (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_subtype_coe))).div_const t
  have hdk_int_A : ∀ t : ℝ, 0 < t → Integrable (differenceKernel t) μA := fun t ht => by
    refine Integrable.mono' (integrable_const (1 / t)) (hdk_meas t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (differenceKernel_nonneg ht s)]
    dsimp only [differenceKernel]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-t * (s : ℝ))]) ht.le
  have hdk_int_B : ∀ t : ℝ, 0 < t → Integrable (differenceKernel t) μB := fun t ht => by
    refine Integrable.mono' (integrable_const (1 / t)) (hdk_meas t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (differenceKernel_nonneg ht s)]
    dsimp only [differenceKernel]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-t * (s : ℝ))]) ht.le
  have hA_bound : ∀ t : ℝ, 0 < t → (∫ s, differenceKernel t s ∂μA) ≤ ∫ s, (s : ℝ) ∂μB := fun t ht =>
    (hdom t ht).trans (integral_mono (hdk_int_B t ht) hB_int (differenceKernel_le_self ht))
  -- Use Fatou's lemma along t_n = 1 / (n + 1) to show ∫⁻ s dμA ≤ ENNReal.ofReal (∫ s dμB)
  have hfatou : (∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA) ≤
      ENNReal.ofReal (∫ s : ℝ≥0, (s : ℝ) ∂μB) := by
    let tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have htn_pos : ∀ n : ℕ, 0 < tn n := fun n => by dsimp only [tn]; positivity
    have htn_tend : Tendsto tn atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall htn_pos⟩
    have hliminf_eq : ∀ s : ℝ≥0,
        ENNReal.ofReal (s : ℝ) = Filter.liminf (fun n => ENNReal.ofReal (differenceKernel (tn n) s)) atTop := by
      intro s
      have h := (ENNReal.continuous_ofReal.tendsto (s : ℝ)).comp ((tendsto_differenceKernel s).comp htn_tend)
      exact h.liminf_eq.symm
    have hle1 : (∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA) ≤
        Filter.liminf (fun n => ∫⁻ s : ℝ≥0, ENNReal.ofReal (differenceKernel (tn n) s) ∂μA) atTop := by
      simp_rw [hliminf_eq]
      refine lintegral_liminf_le fun n => ?_
      exact ENNReal.continuous_ofReal.measurable.comp (hdk_meas (tn n))
    refine hle1.trans ?_
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    have hN_le := hN N le_rfl
    have heq : (∫⁻ s : ℝ≥0, ENNReal.ofReal (differenceKernel (tn N) s) ∂μA) =
        ENNReal.ofReal (∫ s : ℝ≥0, differenceKernel (tn N) s ∂μA) :=
      (ofReal_integral_eq_lintegral_ofReal (hdk_int_A (tn N) (htn_pos N))
        (Filter.Eventually.of_forall fun s => differenceKernel_nonneg (htn_pos N) s)).symm
    exact hN_le.trans (heq.le.trans (ENNReal.ofReal_le_ofReal (hA_bound (tn N) (htn_pos N))))
  have hA_int : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    refine ⟨measurable_subtype_coe.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : (∫⁻ s : ℝ≥0, ENNReal.ofReal ‖(s : ℝ)‖ ∂μA) =
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA :=
      lintegral_congr fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg s)]
    rw [hcongr]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hA_le_B : (∫ s : ℝ≥0, (s : ℝ) ∂μA) ≤ ∫ s : ℝ≥0, (s : ℝ) ∂μB := by
    have heq : ENNReal.ofReal (∫ s : ℝ≥0, (s : ℝ) ∂μA) =
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA :=
      ofReal_integral_eq_lintegral_ofReal hA_int (Filter.Eventually.of_forall fun s => s.2)
    rw [← heq] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfatou
  have hA_tend : Tendsto (fun t => ∫ s, differenceKernel t s ∂μA) (𝓝[>] 0) (𝓝 (∫ s, (s : ℝ) ∂μA)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ)) ?_ ?_ hA_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hdk_int_A t ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (differenceKernel_nonneg ht s)]
        exact differenceKernel_le_self ht s
    · exact Filter.Eventually.of_forall tendsto_differenceKernel
  exact ⟨hA_int, hA_tend, hA_le_B⟩

end OMA.P_mo_363511

theorem OMA.solution : type_of% @OMA.S_mo_363511.main :=
  OMA.P_mo_363511.solution
