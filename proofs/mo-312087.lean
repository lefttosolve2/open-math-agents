import OMAStatements.S_mo_312087

-- Problem: mo-312087
-- Upstream: formal-conjectures statements/mo-312087.lean (declaration OMA.S_mo_312087.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Mathlib circleIntegral.integral_sub_inv_of_mem_ball.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := by
  intro c w R hw
  exact circleIntegral.integral_sub_inv_of_mem_ball hw
