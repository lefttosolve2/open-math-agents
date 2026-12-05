import OMAStatements.S_mo_23404
import Mathlib

open MeasureTheory Set

theorem OMA.aux23404_uniform_integral (g : ℝ → ℝ) :
    ∫ x, g x ∂OMA.S_mo_23404.uniform = 2⁻¹ * ∫ x in (-1 : ℝ)..1, g x := by
  unfold OMA.S_mo_23404.uniform
  rw [integral_smul_measure, intervalIntegral.integral_of_le (by norm_num)]
  simp

theorem OMA.aux23404_uniform_integral_id : ∫ x, x ∂OMA.S_mo_23404.uniform = 0 := by
  rw [OMA.aux23404_uniform_integral (fun x => x)]
  simp

theorem OMA.aux23404_uniform_integral_sq : ∫ x, x ^ 2 ∂OMA.S_mo_23404.uniform = 1 / 3 := by
  rw [OMA.aux23404_uniform_integral (fun x => x ^ 2), integral_pow]
  norm_num

theorem OMA.aux23404_uniform_integrable_id :
    Integrable (fun x : ℝ => x) OMA.S_mo_23404.uniform := by
  unfold OMA.S_mo_23404.uniform
  apply Integrable.smul_measure _ (by simp)
  exact continuous_id.integrableOn_Ioc

theorem OMA.aux23404_uniform_integrable_sq :
    Integrable (fun x : ℝ => x ^ 2) OMA.S_mo_23404.uniform := by
  unfold OMA.S_mo_23404.uniform
  apply Integrable.smul_measure _ (by simp)
  exact (continuous_id.pow 2).integrableOn_Ioc

theorem OMA.aux23404_norm_sq {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ)
    (u : Fin m → ℝ) :
    ‖OMA.S_mo_23404.differences known target u‖ ^ 2
      = ∑ i, known i ^ 2 + ∑ j, (target j - u j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [OMA.S_mo_23404.differences]

theorem OMA.aux23404_inner {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ)
    (u : Fin m → ℝ) :
    inner ℝ (OMA.S_mo_23404.differences known target 0)
        (OMA.S_mo_23404.differences known target u)
      = ∑ i, known i ^ 2 + ∑ j, target j * (target j - u j) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [OMA.S_mo_23404.differences, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero,
    RCLike.inner_apply, conj_trivial]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun j _ => by ring)

open OMA.S_mo_23404 in
theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  have hmeas : ∀ i, Measurable (fun w => U w i) := fun i => (hU i).measurable
  have hint1 : ∀ i, Integrable (fun w => U w i) μ := fun i =>
    (hU i).integrable_comp_of_integrable OMA.aux23404_uniform_integrable_id
  have hint2 : ∀ i, Integrable (fun w => (U w i) ^ 2) μ := fun i =>
    (hU i).integrable_comp_of_integrable OMA.aux23404_uniform_integrable_sq
  have hI1 : ∀ i, ∫ w, U w i ∂μ = 0 := by
    intro i
    rw [← OMA.aux23404_uniform_integral_id, ← (hU i).map_eq]
    exact (integral_map (hmeas i).aemeasurable (f := fun x : ℝ => x)
      continuous_id.aestronglyMeasurable).symm
  have hI2 : ∀ i, ∫ w, (U w i) ^ 2 ∂μ = 1 / 3 := by
    intro i
    rw [← OMA.aux23404_uniform_integral_sq, ← (hU i).map_eq]
    exact (integral_map (hmeas i).aemeasurable (f := fun x : ℝ => x ^ 2)
      (continuous_pow 2).aestronglyMeasurable).symm
  have hexp : ∀ j, (fun w => (target j - U w j) ^ 2)
      = fun w => (target j ^ 2 - (2 * target j) * U w j) + (U w j) ^ 2 := by
    intro j; funext w; ring
  have hterm_int : ∀ j, Integrable (fun w => (target j - U w j) ^ 2) μ := by
    intro j
    rw [hexp j]
    exact ((integrable_const _).sub ((hint1 j).const_mul _)).add (hint2 j)
  have hterm : ∀ j, ∫ w, (target j - U w j) ^ 2 ∂μ = target j ^ 2 + 1 / 3 := by
    intro j
    have ha : Integrable (fun w => target j ^ 2 - (2 * target j) * U w j) μ :=
      (integrable_const _).sub ((hint1 j).const_mul _)
    rw [hexp j, integral_add ha (hint2 j),
      integral_sub (integrable_const _) ((hint1 j).const_mul _), integral_const_mul, hI1, hI2]
    simp
  have hN2 : ∀ w, ‖differences known target (U w)‖ ^ 2
      = ∑ i, known i ^ 2 + ∑ j, (target j - U w j) ^ 2 :=
    fun w => OMA.aux23404_norm_sq _ _ _
  have hD0 : ‖differences known target 0‖ ^ 2 = ∑ i, known i ^ 2 + ∑ j, target j ^ 2 := by
    rw [OMA.aux23404_norm_sq]
    simp
  have hN2_int : Integrable (fun w => ‖differences known target (U w)‖ ^ 2) μ := by
    simp only [hN2]
    exact (integrable_const _).add (integrable_finsetSum _ (fun j _ => hterm_int j))
  have hN2_val : ∫ w, ‖differences known target (U w)‖ ^ 2 ∂μ
      = ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    simp only [hN2]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hterm_int j)),
      integral_finsetSum _ (fun j _ => hterm_int j), hD0]
    simp only [hterm, Finset.sum_add_distrib]
    simp
    ring
  have hNmeas : Measurable (fun w => ‖differences known target (U w)‖) := by
    have h : (fun w => ‖differences known target (U w)‖)
        = fun w => Real.sqrt (∑ i, known i ^ 2 + ∑ j, (target j - U w j) ^ 2) := by
      funext w
      rw [← hN2, Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    apply Measurable.sqrt
    apply Measurable.add measurable_const
    apply Finset.measurable_sum
    intro j _
    exact (measurable_const.sub (hmeas j)).pow_const 2
  have hN_int : Integrable (fun w => ‖differences known target (U w)‖) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hN2_int)
      hNmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖differences known target (U w)‖ - 1),
      norm_nonneg (differences known target (U w))]
  have hexp2 : ∀ c : ℝ, (fun w => (‖differences known target (U w)‖ - c) ^ 2)
      = fun w => (‖differences known target (U w)‖ ^ 2
          - (2 * c) * ‖differences known target (U w)‖) + c ^ 2 := by
    intro c; funext w; ring
  have hvar : ∀ c : ℝ, ∫ w, (‖differences known target (U w)‖ - c) ^ 2 ∂μ
      = ∫ w, ‖differences known target (U w)‖ ^ 2 ∂μ
        - (2 * c) * ∫ w, ‖differences known target (U w)‖ ∂μ + c ^ 2 := by
    intro c
    have ha : Integrable (fun w => ‖differences known target (U w)‖ ^ 2
        - (2 * c) * ‖differences known target (U w)‖) μ :=
      hN2_int.sub (hN_int.const_mul _)
    rw [hexp2 c, integral_add ha (integrable_const _),
      integral_sub hN2_int (hN_int.const_mul _), integral_const_mul, integral_const]
    simp
  have hupper : (∫ w, ‖differences known target (U w)‖ ∂μ) ^ 2
      ≤ ∫ w, ‖differences known target (U w)‖ ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ w, (‖differences known target (U w)‖
        - ∫ w, ‖differences known target (U w)‖ ∂μ) ^ 2 ∂μ :=
      integral_nonneg (fun w => sq_nonneg _)
    rw [hvar] at h0
    nlinarith
  have hinner_int : ∀ j, Integrable (fun w => target j * (target j - U w j)) μ := fun j =>
    ((integrable_const _).sub (hint1 j)).const_mul _
  have hinner_val : ∀ j, ∫ w, target j * (target j - U w j) ∂μ = target j ^ 2 := by
    intro j
    rw [integral_const_mul, integral_sub (integrable_const _) (hint1 j), hI1]
    simp
    ring
  have hIP_int : Integrable (fun w => inner ℝ (differences known target 0)
      (differences known target (U w))) μ := by
    simp only [OMA.aux23404_inner]
    exact (integrable_const _).add (integrable_finsetSum _ (fun j _ => hinner_int j))
  have hIP_val : ∫ w, inner ℝ (differences known target 0)
      (differences known target (U w)) ∂μ = ‖differences known target 0‖ ^ 2 := by
    simp only [OMA.aux23404_inner]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hinner_int j)),
      integral_finsetSum _ (fun j _ => hinner_int j), hD0]
    simp only [hinner_val]
    simp
  have hlow : ‖differences known target 0‖ ^ 2
      ≤ ‖differences known target 0‖ * ∫ w, ‖differences known target (U w)‖ ∂μ := by
    rw [← hIP_val, ← integral_const_mul]
    exact integral_mono hIP_int (hN_int.const_mul _) (fun w => real_inner_le_norm _ _)
  have hNnn : 0 ≤ ∫ w, ‖differences known target (U w)‖ ∂μ :=
    integral_nonneg (fun w => norm_nonneg _)
  refine ⟨?_, ?_⟩
  · rcases (norm_nonneg (differences known target 0)).eq_or_lt with h | h
    · rw [← h]; exact hNnn
    · refine le_of_mul_le_mul_left ?_ h
      nlinarith
  · apply Real.le_sqrt_of_sq_le
    rw [← hN2_val]
    exact hupper
