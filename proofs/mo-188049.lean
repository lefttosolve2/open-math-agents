import OMAStatements.S_mo_188049

-- Problem: mo-188049
-- Upstream: formal-conjectures statements/mo-188049.lean (declaration OMA.S_mo_188049.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. entrywise, sin squared plus cos squared equals 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  have h := Real.sin_sq_add_cos_sq a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_188049.R, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]
