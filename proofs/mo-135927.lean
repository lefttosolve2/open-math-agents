import OMAStatements.S_mo_135927
import Mathlib

namespace OMA.P135927

noncomputable def F (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (√2 * t))

lemma F_gt (t : ℝ) : -2 < F t := by
  unfold F
  by_contra hc
  have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
  have h2 := Real.neg_one_le_cos (2 * Real.pi * (√2 * t))
  have e1 : Real.cos (2 * Real.pi * t) = -1 := by linarith
  have e2 : Real.cos (2 * Real.pi * (√2 * t)) = -1 := by linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp e1
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp e2
  have hpi := Real.pi_pos
  have hk' : (1 + 2 * (k : ℝ)) = 2 * t := by
    have : (1 + 2 * (k : ℝ) - 2 * t) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hm' : (1 + 2 * (m : ℝ)) = 2 * (√2 * t) := by
    have : (1 + 2 * (m : ℝ) - 2 * (√2 * t)) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hne : (1 + 2 * k : ℤ) ≠ 0 := by omega
  have hirr := irrational_sqrt_two.mul_intCast hne
  apply hirr.ne_int (1 + 2 * m)
  push_cast
  rw [hk', hm']
  ring

lemma F_approx (ε : ℝ) (hε : 0 < ε) : ∃ t, F t < -2 + ε := by
  have hd : Dense (AddSubgroup.closure {√2, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  set c : ℝ := (1 - √2) / 2
  set δ : ℝ := min 1 (ε / 32)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  obtain ⟨z, hz, hcz⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ c) δ hδ
  obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  simp only [zsmul_eq_mul, mul_one] at hcz ⊢
  refine ⟨k + 1 / 2, ?_⟩
  set e : ℝ := (k : ℝ) * √2 + m - c
  have he : |e| < δ := by
    rw [Real.dist_eq, abs_sub_comm] at hcz; exact hcz
  have c1 : Real.cos (2 * Real.pi * (k + 1 / 2)) = -1 :=
    Real.cos_eq_neg_one_iff.mpr ⟨k, by ring⟩
  have c2 : Real.cos (2 * Real.pi * (√2 * (k + 1 / 2))) = - Real.cos (2 * Real.pi * e) := by
    have : 2 * Real.pi * (√2 * (k + 1 / 2)) = (2 * Real.pi * e + Real.pi) - (m : ℝ) * (2 * Real.pi) := by
      simp only [e, c]; ring
    rw [this, Real.cos_sub_int_mul_two_pi, Real.cos_add_pi]
  have c3 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * e)
  unfold F
  rw [c1, c2]
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have he2 : e ^ 2 < δ ^ 2 := by
    have := abs_nonneg e
    rw [← sq_abs]; nlinarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 32 := min_le_right _ _
  have hpe : (2 * Real.pi * e) ^ 2 ≤ 64 * e ^ 2 := by
    have : Real.pi ^ 2 ≤ 16 := by nlinarith
    have := sq_nonneg e
    nlinarith
  nlinarith



open MeasureTheory

noncomputable def p (c : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c

noncomputable def μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (4 : ENNReal)⁻¹ • (Measure.dirac (p 1) + Measure.dirac (-p 1) +
    Measure.dirac (p √2) + Measure.dirac (-p √2))

lemma μ_prob : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 + 1 + 1 + 1 : ENNReal) = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma inner_p (ξ : EuclideanSpace ℝ (Fin 1)) (c : ℝ) : inner ℝ ξ (p c) = c * ξ 0 := by
  simp [p, EuclideanSpace.inner_single_right]

lemma transform_eq (ξ : EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_135927.transform μ ξ = F (ξ 0) / 2 := by
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin 1) =>
      Real.cos (2 * Real.pi * inner ℝ ξ x) := by fun_prop
  have hi : ∀ a, Integrable (fun x : EuclideanSpace ℝ (Fin 1) =>
      Real.cos (2 * Real.pi * inner ℝ ξ x)) (Measure.dirac a) :=
    fun a => integrable_dirac enorm_lt_top
  unfold OMA.S_mo_135927.transform μ
  rw [integral_smul_measure, integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _),
    integral_add_measure (hi _) (hi _)]
  rw [integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [inner_neg_right, inner_p, F, mul_neg, Real.cos_neg, smul_eq_mul]
  rw [ENNReal.toReal_inv, one_mul]
  have : (4 : ENNReal).toReal = 4 := by norm_num
  rw [this]
  ring

end OMA.P135927


open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  have := OMA.P135927.μ_prob
  set P : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2 with hP
  have hs2 : √2 ≤ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hmem : ∀ c : ℝ, |c| ≤ 2 → OMA.P135927.p c ∉ Pᶜ ∧ -OMA.P135927.p c ∉ Pᶜ := by
    intro c hc
    simp [hP, OMA.P135927.p, hc]
  have hsupp : OMA.P135927.μ Pᶜ = 0 := by
    have hms : MeasurableSet Pᶜ := Metric.isClosed_closedBall.measurableSet.compl
    obtain ⟨a1, a2⟩ := hmem 1 (by norm_num)
    obtain ⟨b1, b2⟩ := hmem √2 (by rw [abs_of_nonneg (Real.sqrt_nonneg 2)]; exact hs2)
    simp only [OMA.P135927.μ, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ hms, Set.indicator_of_notMem a1, Set.indicator_of_notMem a2,
      Set.indicator_of_notMem b1, Set.indicator_of_notMem b2]
    simp
  have hrefl : Measure.map (fun x : EuclideanSpace ℝ (Fin 1) => -x) OMA.P135927.μ =
      OMA.P135927.μ := by
    simp only [OMA.P135927.μ]
    rw [Measure.map_smul, Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
      Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, neg_neg, neg_neg]
    congr 1
    abel
  have hint : (interior P).Nonempty :=
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 2, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self two_pos⟩⟩
  have hsymm : ∀ x, x ∈ P ↔ -x ∈ P := by
    intro x; simp [hP]
  obtain ⟨ξ, hξ⟩ := h 1 P (isCompact_closedBall 0 2) (convex_closedBall 0 2) hint hsymm
    OMA.P135927.μ hsupp hrefl
  obtain ⟨t, ht⟩ := OMA.P135927.F_approx (OMA.P135927.F (ξ 0) + 2)
    (by linarith [OMA.P135927.F_gt (ξ 0)])
  have := hξ (OMA.P135927.p t)
  rw [OMA.P135927.transform_eq, OMA.P135927.transform_eq] at this
  have hp : (OMA.P135927.p t) 0 = t := by simp [OMA.P135927.p]
  rw [hp] at this
  linarith

