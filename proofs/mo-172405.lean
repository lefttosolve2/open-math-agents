import OMAStatements.S_mo_172405

open scoped Pointwise

-- AA^{-1}A contains A, witnessed by a*a^{-1}*a=a.
theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A x hx
  have hi : x⁻¹ ∈ A⁻¹ := Set.inv_mem_inv.mpr hx
  simpa [mul_inv_cancel] using
    (Set.mul_mem_mul (Set.mul_mem_mul hx hi) hx :
      (x * x⁻¹) * x ∈ (A * A⁻¹) * A)


