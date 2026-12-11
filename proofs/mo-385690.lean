import OMAStatements.S_mo_385690
theorem OMA.solution : type_of% @OMA.S_mo_385690.main := by
  intro E _ _ _ ⟨C, α, hα, hb⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact hu (norm_eq_zero.mp (le_antisymm (by simpa [Real.zero_rpow hα.ne'] using hb u 0) (norm_nonneg u)))
