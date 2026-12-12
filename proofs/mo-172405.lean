import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have h_inv : a⁻¹ ∈ A⁻¹ := by
    simpa using ha
  have h_mul : a * a⁻¹ ∈ A * A⁻¹ := Set.mul_mem_mul ha h_inv
  have h_final : (a * a⁻¹) * a ∈ (A * A⁻¹) * A := Set.mul_mem_mul h_mul ha
  have h_eq : (a * a⁻¹) * a = a := by
    calc
      (a * a⁻¹) * a = a * (a⁻¹ * a) := by rw [mul_assoc]
      _ = a * 1 := by rw [inv_mul_cancel]
      _ = a := by rw [mul_one]
  simpa [h_eq] using h_final
