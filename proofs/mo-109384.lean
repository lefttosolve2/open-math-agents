import OMAStatements.S_mo_109384
import Mathlib

namespace OMA.P_mo_109384

open MeasureTheory ProbabilityTheory

noncomputable def μ0 : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

def X0 : ℕ → Bool → ℝ := fun i ω => if i = 1 then 0 else (if ω then -4 else -3)

def lab : ℕ → Bool → Bool := fun i _ => decide (i ≠ 1)

lemma μ0_univ : μ0 Set.univ = 1 := by
  simp only [μ0, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

instance : IsProbabilityMeasure μ0 := ⟨μ0_univ⟩

lemma μ0_true : μ0 {true} = 2⁻¹ := by
  rw [μ0, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

lemma meas (f : Bool → ℝ) : Measurable f := Measurable.of_discrete

lemma map_ne : μ0.map (X0 0) ≠ μ0.map (X0 1) := by
  intro h
  have := congrArg (fun ν : Measure ℝ => ν {0}) h
  rw [Measure.map_apply (meas _) (measurableSet_singleton 0),
    Measure.map_apply (meas _) (measurableSet_singleton 0)] at this
  have e1 : X0 0 ⁻¹' {0} = ∅ := by
    ext ω; cases ω <;> simp [X0]
  have e2 : X0 1 ⁻¹' {0} = Set.univ := by
    ext ω; simp [X0]
  rw [e1, e2, measure_empty, μ0_univ] at this
  exact zero_ne_one this

lemma not_indep : ¬ iIndepFun X0 μ0 := by
  intro h
  have h2 := (h.indepFun (i := 0) (j := 2) (by decide)).measure_inter_preimage_eq_mul
    {-4} {-4} (measurableSet_singleton _) (measurableSet_singleton _)
  have e : X0 0 ⁻¹' {-4} = {true} := by
    ext ω; cases ω <;> norm_num [X0]
  have e' : X0 2 ⁻¹' {-4} = {true} := by
    ext ω; cases ω <;> norm_num [X0]
  rw [e, e', Set.inter_self, μ0_true] at h2
  have := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul] at this
  norm_num at this

lemma mean_A : (∫ x : ℝ, x ∂(μ0.map (X0 0))) = -7 / 2 := by
  show ∫ x : ℝ, id x ∂(μ0.map (X0 0)) = _
  rw [integral_map (meas _).aemeasurable aestronglyMeasurable_id]
  simp only [μ0, id]
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  norm_num [X0]

lemma mean_B : (∫ x : ℝ, x ∂(μ0.map (X0 1))) = 0 := by
  show ∫ x : ℝ, id x ∂(μ0.map (X0 1)) = _
  rw [integral_map (meas _).aemeasurable aestronglyMeasurable_id]
  simp [X0]

end OMA.P_mo_109384

open MeasureTheory ProbabilityTheory OMA.P_mo_109384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro h
  haveI hA : IsProbabilityMeasure (μ0.map (X0 0)) :=
    Measure.isProbabilityMeasure_map (meas _).aemeasurable
  haveI hB : IsProbabilityMeasure (μ0.map (X0 1)) :=
    Measure.isProbabilityMeasure_map (meas _).aemeasurable
  have key := h (Ω := Bool) μ0 X0 lab (fun _ => 0) (μ0.map (X0 0)) (μ0.map (X0 1)) 4
    (fun i => meas _) (fun i => Measurable.of_discrete)
    (by intro i ω; unfold X0; split_ifs <;> norm_num)
    not_indep ⟨0, 1, map_ne⟩
    (isStoppingTime_const _ _)
    (integrable_const _)
    (by
      intro j s hs
      by_cases hj : j = 0
      · subst hj
        have : {ω : Bool | 0 ≤ (fun _ : Bool => (0 : ℕ)) ω} = Set.univ := by ext ω; simp
        simp only [this, Set.univ_inter, μ0_univ, one_mul]
      · have : {ω : Bool | j ≤ (fun _ : Bool => (0 : ℕ)) ω} = ∅ := by
          ext ω; simp; omega
        simp only [this, Set.empty_inter, measure_empty, zero_mul])
    map_ne
    (by
      intro i s hs
      by_cases hi : i = 1
      · subst hi
        simp [lab]
      · have e1 : {ω : Bool | lab i ω = true ∧ X0 i ω ∈ s} = X0 0 ⁻¹' s := by
          ext ω; simp [lab, X0, hi]
        have e2 : {ω : Bool | lab i ω = true} = Set.univ := by
          ext ω; simp [lab, hi]
        rw [e1, e2, μ0_univ, one_mul, Measure.map_apply (meas _) hs])
    (by
      intro i s hs
      by_cases hi : i = 1
      · subst hi
        have e1 : {ω : Bool | lab 1 ω = false ∧ X0 1 ω ∈ s} = X0 1 ⁻¹' s := by
          ext ω; simp [lab]
        have e2 : {ω : Bool | lab 1 ω = false} = Set.univ := by
          ext ω; simp [lab]
        rw [e1, e2, μ0_univ, one_mul, Measure.map_apply (meas _) hs]
      · simp [lab, hi])
    ((integrable_map_measure aestronglyMeasurable_id (meas _).aemeasurable).2
      Integrable.of_finite)
    ((integrable_map_measure aestronglyMeasurable_id (meas _).aemeasurable).2
      Integrable.of_finite)
    (by rw [mean_A]; norm_num)
    (by rw [mean_B]; norm_num)
    (Filter.Eventually.of_forall fun ω => by simp [OMA.S_mo_109384.labeledCount])
  have k1 := key.1
  simp [OMA.S_mo_109384.stoppedSum] at k1
