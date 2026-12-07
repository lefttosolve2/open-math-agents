import OMAStatements.S_mo_284505

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨MeasureTheory.Measure.dirac_apply_of_mem (by simp), ?_, ?_, ?_⟩
  · rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Ioo]
    simp
  · rw [MeasureTheory.integral_dirac]
    simp
  · rw [MeasureTheory.integral_dirac]
    simp
