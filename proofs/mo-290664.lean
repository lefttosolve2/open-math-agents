import OMAStatements.S_mo_290664

open MeasureTheory ProbabilityTheory Set OMA.S_mo_290664

theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t C row
  let Z (ω : Ω) (e : Edges n) := X e ω
  have hZ : Measurable Z := measurable_pi_iff.mpr hX
  have hC : C = Set.pi univ (fun _ => Icc (0 : ℝ) 1) := by
    ext z
    simp only [C, mem_ofPred_eq, mem_pi, mem_univ, true_implies]
  have hMap : P.map Z = volume.restrict C := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e => (hX e).aemeasurable)).mp hInd]
    simp_rw [hUniform]
    rw [hC, volume_pi, Measure.restrict_pi_pi]
  have hRow (i : Fin n) : Measurable (fun z => row z i) := by
    dsimp only [row]
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    unfold OMA.S_mo_290664.offDiag
    split
    · exact measurable_pi_apply _
    · split
      · exact measurable_pi_apply _
      · exact measurable_const
  have hEval (S : Set (Edges n → ℝ)) (hS : MeasurableSet S) :
      P (Z ⁻¹' S) = volume (S ∩ C) := by
    rw [← Measure.map_apply hZ hS, hMap, Measure.restrict_apply hS]
  have hl : MeasurableSet {z | ∀ i, row z i ≤ t} := by
    rw [show {z | ∀ i, row z i ≤ t} = (⋂ i, {z | row z i ≤ t}) by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (hRow i) measurable_const
  have hu : MeasurableSet {z | ∀ i, t ≤ row z i} := by
    rw [show {z | ∀ i, t ≤ row z i} = (⋂ i, {z | t ≤ row z i}) by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hRow i)
  exact ⟨hEval _ hl, hEval _ hu⟩
