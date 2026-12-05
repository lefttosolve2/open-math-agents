import OMAStatements.S_mo_109384
import Mathlib

namespace W5B
open MeasureTheory ProbabilityTheory

noncomputable def μ0 : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure μ0 := ⟨by
  simp [μ0]
  exact ENNReal.inv_two_add_inv_two⟩

noncomputable def lawB : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure lawB := ⟨by
  simp [lawB]
  exact ENNReal.inv_two_add_inv_two⟩

noncomputable def X : ℕ → Bool → ℝ := fun i ω => if i = 0 then -3 else if ω then 1 else -1

def lab : ℕ → Bool → Bool := fun i _ => decide (i = 0)

theorem refute : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro h
  have hX : ∀ i, Measurable (X i) := fun i => measurable_of_finite _
  have hL : ∀ i, Measurable (lab i) := fun i => measurable_of_finite _
  have key := @h Bool _ μ0 _ X lab (fun _ => 0) (Measure.dirac (-3)) lawB _ _ 3 hX hL
    (by
      intro i ω
      unfold X
      split_ifs <;> norm_num)
    (by
      intro hind
      have h12 := (hind.indepFun (show (1 : ℕ) ≠ 2 by norm_num)).measure_inter_preimage_eq_mul
        {1} {1} (measurableSet_singleton _) (measurableSet_singleton _)
      have hpre : X 1 ⁻¹' {1} = {true} := by
        ext ω; cases ω <;> norm_num [X]
      have hpre2 : X 2 ⁻¹' {1} = {true} := by
        ext ω; cases ω <;> norm_num [X]
      rw [hpre, hpre2, Set.inter_self] at h12
      have hv : μ0 {true} = 2⁻¹ := by
        simp [μ0]
      rw [hv] at h12
      have : (2⁻¹ : ENNReal) * 2⁻¹ ≠ 2⁻¹ := by
        rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
        norm_num
      exact this h12.symm)
    (by
      refine ⟨0, 1, fun heq => ?_⟩
      have := congrArg (fun m : Measure ℝ => m {-3}) heq
      rw [Measure.map_apply (hX 0) (measurableSet_singleton _),
        Measure.map_apply (hX 1) (measurableSet_singleton _)] at this
      have h0 : X 0 ⁻¹' {-3} = Set.univ := by ext ω; simp [X]
      have h1 : X 1 ⁻¹' {-3} = ∅ := by
        ext ω; cases ω <;> norm_num [X]
      rw [h0, h1] at this
      simp only [measure_univ, measure_empty] at this
      exact one_ne_zero this)
    (OMA.S_mo_109384.past X hX |> fun f => isStoppingTime_const f (0 : ℕ))
    (by simp)
    (by
      intro j s _
      simp only
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        simp only [Nat.zero_le, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul]
      · have : {ω : Bool | j ≤ (fun _ => (0 : ℕ)) ω} = ∅ := by
          ext ω; simp; omega
        simp only at this
        rw [this]; simp)
    (by
      intro heq
      have := congrArg (fun m : Measure ℝ => m {-3}) heq
      simp [lawB, Measure.dirac_apply] at this
      norm_num [Set.indicator] at this)
    (by
      intro i s hs
      by_cases hi : i = 0
      · subst hi; simp [lab, X, Measure.dirac_apply, Set.indicator]
        by_cases h3 : (-3 : ℝ) ∈ s <;> simp [h3, measure_univ]
      · have : {ω : Bool | lab i ω = true ∧ X i ω ∈ s} = ∅ := by
          ext ω; simp [lab, hi]
        have h2 : {ω : Bool | lab i ω = true} = ∅ := by
          ext ω; simp [lab, hi]
        rw [this, h2]; simp)
    (by
      intro i s hs
      by_cases hi : i = 0
      · have : {ω : Bool | lab i ω = false ∧ X i ω ∈ s} = ∅ := by
          ext ω; simp [lab, hi]
        have h2 : {ω : Bool | lab i ω = false} = ∅ := by
          ext ω; simp [lab, hi]
        rw [this, h2]; simp
      · have : {ω : Bool | lab i ω = false ∧ X i ω ∈ s} = {ω | X i ω ∈ s} := by
          ext ω; simp [lab, hi]
        have h2 : {ω : Bool | lab i ω = false} = Set.univ := by
          ext ω; simp [lab, hi]
        rw [this, h2, measure_univ, one_mul]
        simp only [μ0, lawB, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, X,
          if_neg hi]
        simp [Set.indicator])
    (by
      exact integrable_dirac (by simp))
    (by
      unfold lawB
      refine Integrable.smul_measure (Integrable.add_measure ?_ ?_) (by simp)
      · exact integrable_dirac (by simp)
      · exact integrable_dirac (by simp))
    (by simp <;> norm_num)
    (by
      unfold lawB
      rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
        (integrable_dirac (by simp))]
      simp)
    (by
      filter_upwards with ω
      simp [OMA.S_mo_109384.labeledCount])
  have h1 := key.1
  simp [OMA.S_mo_109384.stoppedSum] at h1

end W5B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := W5B.refute
