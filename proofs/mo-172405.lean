import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have h1 : (1 : G) ∈ A * A⁻¹ := by
    rw [Set.mem_mul]
    refine ⟨a, ha, a⁻¹, ?_, mul_inv_cancel a⟩
    simp [Set.mem_inv, ha]
  rw [Set.mem_mul]
  exact ⟨1, h1, a, ha, one_mul a⟩
