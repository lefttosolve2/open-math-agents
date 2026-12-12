import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G inst A x hx
  apply Set.mem_mul.mpr
  refine ⟨1, ?_, x, hx, one_mul x⟩
  apply Set.mem_mul.mpr
  refine ⟨x, hx, x⁻¹, ?_, mul_inv_cancel x⟩
  simpa using hx