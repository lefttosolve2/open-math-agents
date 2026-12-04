import OMAStatements.S_mo_111344

-- Problem: mo-111344
-- Upstream: formal-conjectures statements/mo-111344.lean (declaration OMA.S_mo_111344.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det (A^T A) = det(A)^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  refine ⟨by rw [Matrix.det_mul, Matrix.det_transpose, sq], ?_⟩
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact ⟨fun h ha => h (by rw [ha, zero_mul]), fun h => mul_ne_zero h h⟩
