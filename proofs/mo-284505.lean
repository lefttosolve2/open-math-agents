import OMAStatements.S_mo_284505

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MeasureTheory.Measure.dirac_apply' _ measurableSet_Icc]
  · simp [MeasureTheory.Measure.dirac_apply' _ measurableSet_Ioo]
  · rw [MeasureTheory.integral_dirac]; simp
  · rw [MeasureTheory.integral_dirac]; simp
