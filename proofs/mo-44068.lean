import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  intro M
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hh : M^2 = M+1 := by decide +kernel
  intro n _
  simp only [pow_add, hh, pow_one, mul_add, mul_one, Matrix.add_apply]
