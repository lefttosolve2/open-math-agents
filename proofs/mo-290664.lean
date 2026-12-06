import OMAStatements.S_mo_290664
import Mathlib

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t
  dsimp only
  have hY : Measurable (fun ω e => X e ω) := measurable_pi_iff.2 hX
  have hC : {z : OMA.S_mo_290664.Edges n → ℝ | ∀ e, z e ∈ Icc (0 : ℝ) 1} =
      Set.univ.pi (fun _ => Icc (0 : ℝ) 1) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
  have hmap : P.map (fun ω e => X e ω) =
      (volume : Measure (OMA.S_mo_290664.Edges n → ℝ)).restrict
        (Set.univ.pi (fun _ => Icc (0 : ℝ) 1)) := by
    rw [hInd.map_fun_eq_pi_map (fun e => (hX e).aemeasurable), volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext e
    exact hUniform e
  have key : ∀ S : Set (OMA.S_mo_290664.Edges n → ℝ), MeasurableSet S →
      P {ω | (fun e => X e ω) ∈ S} = volume (S ∩ {z | ∀ e, z e ∈ Icc (0 : ℝ) 1}) := by
    intro S hS
    have h := Measure.map_apply (μ := P) hY hS
    rw [hmap, Measure.restrict_apply hS] at h
    rw [hC]
    exact h.symm
  have hoff : ∀ i j, Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ =>
      OMA.S_mo_290664.offDiag z i j) := by
    intro i j
    by_cases h : i < j
    · simp only [OMA.S_mo_290664.offDiag, dif_pos h]
      exact measurable_pi_apply _
    · by_cases h' : j < i
      · simp only [OMA.S_mo_290664.offDiag, dif_neg h, dif_pos h']
        exact measurable_pi_apply _
      · simp only [OMA.S_mo_290664.offDiag, dif_neg h, dif_neg h']
        exact measurable_const
  have hrow : ∀ i, Measurable (fun z : OMA.S_mo_290664.Edges n → ℝ =>
      1 + ∑ j, OMA.S_mo_290664.offDiag z i j) := fun i =>
    measurable_const.add (Finset.measurable_sum _ (fun j _ => hoff i j))
  constructor
  · have hS : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ |
        ∀ i, 1 + ∑ j, OMA.S_mo_290664.offDiag z i j ≤ t} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (hrow i) measurable_const
    exact key _ hS
  · have hS : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ |
        ∀ i, t ≤ 1 + ∑ j, OMA.S_mo_290664.offDiag z i j} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hrow i)
    exact key _ hS
