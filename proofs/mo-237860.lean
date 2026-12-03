import OMAStatements.S_mo_237860

-- Problem: mo-237860
-- Upstream: formal-conjectures statements/mo-237860.lean (declaration OMA.S_mo_237860.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compute both 2-by-2 matrix products entrywise and cancel the nonzero rational entry with its inverse.
-/

-- Agent: codex
-- Model: gpt-6.2

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> ext i j <;> rw [Matrix.mul_apply] <;> fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_237860.skew, Fin.sum_univ_two, ha]
