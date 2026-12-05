import OMAStatements.S_mo_23404

namespace OMA.P_mo_23404

open OMA.S_mo_23404 MeasureTheory Set
open scoped ENNReal BigOperators

private lemma integral_uniform_id : ∫ x : ℝ, x ∂uniform = 0 := by
  dsimp only [uniform]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h1 : (∫ x : ℝ, x ∂volume.restrict (Ioc (-1 : ℝ) 1)) = ∫ x in (-1 : ℝ)..1, x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [h1, integral_id]
  norm_num

private lemma integral_uniform_sq : ∫ x : ℝ, x ^ 2 ∂uniform = 1 / 3 := by
  dsimp only [uniform]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h1 : (∫ x : ℝ, x ^ 2 ∂volume.restrict (Ioc (-1 : ℝ) 1)) = ∫ x in (-1 : ℝ)..1, x ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [h1, integral_pow]
  norm_num

private lemma integrable_uniform_id : Integrable (fun x : ℝ => x) uniform := by
  dsimp only [uniform]
  have h1 : IntegrableOn (fun x : ℝ => x) (Ioc (-1 : ℝ) 1) volume :=
    (continuous_id.integrableOn_Icc (a := (-1 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
  exact h1.integrable.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))

private lemma integrable_uniform_sq : Integrable (fun x : ℝ => x ^ 2) uniform := by
  dsimp only [uniform]
  have h1 : IntegrableOn (fun x : ℝ => x ^ 2) (Ioc (-1 : ℝ) 1) volume :=
    ((continuous_id.pow 2).integrableOn_Icc (a := (-1 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
  exact h1.integrable.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))

theorem solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  let v₀ : EuclideanSpace ℝ (Fin k ⊕ Fin m) := differences known target 0
  let V : Ω → EuclideanSpace ℝ (Fin k ⊕ Fin m) := fun w => differences known target (U w)
  have hU_int : ∀ i : Fin m, Integrable (fun w => U w i) μ := fun i =>
    (hU i).integrable_comp_of_integrable integrable_uniform_id
  have hU_sq_int : ∀ i : Fin m, Integrable (fun w => (U w i) ^ 2) μ := fun i =>
    (hU i).integrable_comp_of_integrable integrable_uniform_sq
  have hU_mean : ∀ i : Fin m, ∫ w, U w i ∂μ = 0 := fun i => by
    have h := integral_map (hU i).measurable.aemeasurable
      (continuous_id.aestronglyMeasurable (μ := μ.map (fun w => U w i)))
    rw [(hU i).map_eq] at h
    exact h.symm.trans integral_uniform_id
  have hU_sq_mean : ∀ i : Fin m, ∫ w, (U w i) ^ 2 ∂μ = 1 / 3 := fun i => by
    have h := integral_map (hU i).measurable.aemeasurable
      ((continuous_id.pow 2).aestronglyMeasurable (μ := μ.map (fun w => U w i)))
    rw [(hU i).map_eq] at h
    exact h.symm.trans integral_uniform_sq
  have hnorm_sq : ∀ w : Ω,
      ‖V w‖ ^ 2 = ‖v₀‖ ^ 2 - 2 * ∑ i : Fin m, target i * U w i + ∑ i : Fin m, (U w i) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [V, v₀, differences, WithLp.ofLp_toLp, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    have hsub : (∑ i : Fin m, (target i - U w i) ^ 2) =
        (∑ i : Fin m, target i ^ 2) - 2 * (∑ i : Fin m, target i * U w i) +
          ∑ i : Fin m, (U w i) ^ 2 := by
      have hexp : ∀ i : Fin m, (target i - U w i) ^ 2 =
          target i ^ 2 - 2 * (target i * U w i) + (U w i) ^ 2 := fun i => by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hV_sq_int : Integrable (fun w => ‖V w‖ ^ 2) μ := by
    simp_rw [hnorm_sq]
    exact ((integrable_const _).sub
      ((integrable_finsetSum _ fun i _ => (hU_int i).const_mul (target i)).const_mul 2)).add
      (integrable_finsetSum _ fun i _ => hU_sq_int i)
  have hV_aestrongly : AEStronglyMeasurable (fun w => ‖V w‖) μ := by
    have hmeas : AEStronglyMeasurable (fun w => Real.sqrt (‖V w‖ ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hV_sq_int.aestronglyMeasurable
    refine hmeas.congr (Filter.Eventually.of_forall fun w => ?_)
    exact Real.sqrt_sq (norm_nonneg (V w))
  have hV_int : Integrable (fun w => ‖V w‖) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hV_sq_int) hV_aestrongly ?_
    refine Filter.Eventually.of_forall fun w => ?_
    change ‖‖V w‖‖ ≤ 1 + ‖V w‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (V w))]
    nlinarith [sq_nonneg (‖V w‖ - 1)]
  have hV_sq_eval : ∫ w, ‖V w‖ ^ 2 ∂μ = ‖v₀‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [hnorm_sq]
    have h1 : Integrable (fun w => ‖v₀‖ ^ 2 - 2 * ∑ i : Fin m, target i * U w i) μ :=
      (integrable_const _).sub
        ((integrable_finsetSum _ fun i _ => (hU_int i).const_mul (target i)).const_mul 2)
    have h2 : Integrable (fun w => ∑ i : Fin m, (U w i) ^ 2) μ :=
      integrable_finsetSum _ fun i _ => hU_sq_int i
    rw [integral_add h1 h2, integral_sub (integrable_const _)
      ((integrable_finsetSum _ fun i _ => (hU_int i).const_mul (target i)).const_mul 2)]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hU_int i).const_mul (target i),
      integral_finsetSum _ fun i _ => hU_sq_int i]
    have hzero : (∑ i : Fin m, ∫ w, target i * U w i ∂μ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hU_mean i, mul_zero]
    have hthird : (∑ i : Fin m, ∫ w, (U w i) ^ 2 ∂μ) = (m : ℝ) / 3 := by
      simp_rw [hU_sq_mean]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hzero, hthird]
    ring
  constructor
  · -- Lower bound: ‖v₀‖ ≤ ∫ w, ‖V w‖ ∂μ
    by_cases hv0 : ‖v₀‖ = 0
    · rw [hv0]
      exact integral_nonneg fun w => norm_nonneg (V w)
    · have hv0_pos : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg v₀) (Ne.symm hv0)
      have hinner_eq : ∀ w : Ω, inner ℝ v₀ (V w) = ‖v₀‖ ^ 2 - ∑ i : Fin m, target i * U w i := by
        intro w
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
        simp only [V, v₀, differences, dotProduct, star_trivial, WithLp.ofLp_toLp,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero,
          Real.norm_eq_abs, sq_abs]
        have hsub : (∑ i : Fin m, (target i - U w i) * target i) =
            (∑ i : Fin m, target i ^ 2) - ∑ i : Fin m, target i * U w i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsq_k : (∑ i : Fin k, known i * known i) = ∑ i : Fin k, known i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hinner_int : Integrable (fun w => inner ℝ v₀ (V w)) μ := by
        simp_rw [hinner_eq]
        exact (integrable_const _).sub
          (integrable_finsetSum _ fun i _ => (hU_int i).const_mul (target i))
      have hinner_val : ∫ w, inner ℝ v₀ (V w) ∂μ = ‖v₀‖ ^ 2 := by
        simp_rw [hinner_eq]
        rw [integral_sub (integrable_const _)
          (integrable_finsetSum _ fun i _ => (hU_int i).const_mul (target i))]
        rw [integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun i _ => (hU_int i).const_mul (target i)]
        have hzero : (∑ i : Fin m, ∫ w, target i * U w i ∂μ) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hU_mean i, mul_zero]
        rw [hzero, sub_zero]
      have hcs : ∫ w, inner ℝ v₀ (V w) ∂μ ≤ ∫ w, ‖v₀‖ * ‖V w‖ ∂μ :=
        integral_mono hinner_int (hV_int.const_mul ‖v₀‖) fun w => real_inner_le_norm v₀ (V w)
      rw [hinner_val, integral_const_mul] at hcs
      nlinarith
  · -- Upper bound: ∫ w, ‖V w‖ ∂μ ≤ √(‖v₀‖ ^ 2 + m / 3)
    set E := ∫ w, ‖V w‖ ∂μ
    have hE_nonneg : 0 ≤ E := integral_nonneg fun w => norm_nonneg (V w)
    have hsq_le : E ^ 2 ≤ ‖v₀‖ ^ 2 + (m : ℝ) / 3 := by
      have hvar : 0 ≤ ∫ w, (‖V w‖ - E) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
      have hexp : ∀ w, (‖V w‖ - E) ^ 2 = ‖V w‖ ^ 2 - 2 * E * ‖V w‖ + E ^ 2 := fun w => by ring
      simp_rw [hexp] at hvar
      have h1 : Integrable (fun w => ‖V w‖ ^ 2 - 2 * E * ‖V w‖) μ :=
        hV_sq_int.sub (hV_int.const_mul (2 * E))
      rw [integral_add h1 (integrable_const _), integral_sub hV_sq_int (hV_int.const_mul (2 * E)),
        integral_const_mul, integral_const, probReal_univ, one_smul, hV_sq_eval] at hvar
      linarith
    exact Real.le_sqrt_of_sq_le hsq_le

end OMA.P_mo_23404

theorem OMA.solution : type_of% @OMA.S_mo_23404.main :=
  OMA.P_mo_23404.solution
