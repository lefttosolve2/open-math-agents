import OMAStatements.S_mo_290664
import Mathlib

/-!
By independence the joint law of the vector of entries is the product of the uniform laws, that is
Lebesgue measure restricted to the unit cube. Hence for every measurable set S of matrices the
probability that the entries lie in S is the volume of S intersected with the cube. Both row-sum
sets are measurable, being finite intersections of sublevel or superlevel sets of measurable
functions.
-/

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t C row
  have hΦ : Measurable (fun ω (e : OMA.S_mo_290664.Edges n) => X e ω) := measurable_pi_lambda _ hX
  have key : ∀ S : Set (OMA.S_mo_290664.Edges n → ℝ), MeasurableSet S →
      P ((fun ω e => X e ω) ⁻¹' S) = volume (S ∩ C) := by
    intro S hS
    rw [← Measure.map_apply hΦ hS, hInd.map_fun_eq_pi_map (fun e => (hX e).aemeasurable)]
    simp only [hUniform]
    rw [← Measure.restrict_pi_pi (fun _ : OMA.S_mo_290664.Edges n => (volume : Measure ℝ))
      (fun _ => Icc (0 : ℝ) 1), Measure.restrict_apply hS]
    have hC : (Set.univ.pi fun _ : OMA.S_mo_290664.Edges n => Icc (0 : ℝ) 1) = C := by
      ext z
      exact Set.mem_univ_pi
    rw [hC]
    rfl
  have hoff : ∀ i j, Measurable
      (fun z : OMA.S_mo_290664.Edges n → ℝ => OMA.S_mo_290664.offDiag z i j) := by
    intro i j
    by_cases h1 : i < j
    · simp only [OMA.S_mo_290664.offDiag, h1, ↓reduceDIte]
      exact measurable_pi_apply _
    · by_cases h2 : j < i
      · simp only [OMA.S_mo_290664.offDiag, h1, h2, ↓reduceDIte]
        exact measurable_pi_apply _
      · simp only [OMA.S_mo_290664.offDiag, h1, h2, ↓reduceDIte]
        exact measurable_const
  have hrow : ∀ i, Measurable (fun z => row z i) := fun i =>
    (Finset.measurable_sum _ fun j _ => hoff i j).const_add 1
  have h1 : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, row z i ≤ t} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hrow i) measurable_const
  have h2 : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, t ≤ row z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hrow i)
  exact ⟨key _ h1, key _ h2⟩
