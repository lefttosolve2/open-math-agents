import OMAStatements.S_mo_134452

-- Problem: mo-134452
-- Upstream: formal-conjectures statements/mo-134452.lean (declaration OMA.S_mo_134452.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det of the commutator is 1, and it equals the product of the diagonal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have hA : (↑A⁻¹ : Matrix (Fin n) (Fin n) ℂ).det * (↑A : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have hB : (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det * (↑B : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [← Matrix.det_diagonal, ← h]
  simp only [Units.val_mul, Matrix.det_mul]
  linear_combination ((↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det * (↑B : Matrix (Fin n) (Fin n) ℂ).det) * hA + hB
