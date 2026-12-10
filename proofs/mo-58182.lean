import OMAStatements.S_mo_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  simp_rw [Complex.exp_nat_mul]
  exact geom_sum_Ico hc (by omega)
