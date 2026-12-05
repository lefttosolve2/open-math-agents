import OMAStatements.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · ext m
    simp only [Set.mem_inter_iff, OMA.S_mo_225392.upper, OMA.S_mo_225392.lower,
      OMA.S_mo_225392.torus, Set.mem_setOf_eq]
    tauto
  · intro h
    have hm : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      simp [OMA.S_mo_225392.upper, Matrix.det_fin_two]
    rw [h] at hm
    simp [OMA.S_mo_225392.lower] at hm
  · simp [OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, Matrix.det_fin_two, ht]
