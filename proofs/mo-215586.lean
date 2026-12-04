import OMAStatements.S_mo_215586

-- Problem: mo-215586
-- Upstream: formal-conjectures statements/mo-215586.lean (declaration OMA.S_mo_215586.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det (A^-1 B) = det(A)^-1 det B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B h
  have h0 : A.det ≠ 0 := h.ne_zero
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp
