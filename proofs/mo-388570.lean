import OMAStatements.S_mo_388570

-- Problem: mo-388570
-- Upstream: formal-conjectures statements/mo-388570.lean (declaration OMA.S_mo_388570.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. max a b <= a + b <= c + d <= 2 max c d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb h
  have h1 : max a b ≤ a + b := max_le (by linarith) (by linarith)
  have h2 : c + d ≤ 2 * max c d := by linarith [le_max_left c d, le_max_right c d]
  linarith
