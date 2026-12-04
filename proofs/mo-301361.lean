import OMAStatements.S_mo_301361

-- Problem: mo-301361
-- Upstream: formal-conjectures statements/mo-301361.lean (declaration OMA.S_mo_301361.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The 1x1 Gram matrix is 1 + 1 + 1; finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  refine ⟨?_, by decide⟩
  rw [Matrix.det_unique]
  first
    | (simp [Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_301361.boundary]; norm_num)
    | simp [Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_301361.boundary]
