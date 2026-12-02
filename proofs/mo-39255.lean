import OMAStatements.S_mo_39255

theorem OMA.solution : type_of% @OMA.S_mo_39255.main := by
  intro n B v hB
  let U : Matrix (Fin n) Unit ℂ := Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ))
  let V : Matrix Unit (Fin n) ℂ := Matrix.replicateRow Unit v
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hfac : B + U * V = B * (1 + (B⁻¹ * U) * V) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
  simp only [Matrix.mul_assoc, U, V]
