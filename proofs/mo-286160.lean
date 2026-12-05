import OMAStatements.S_mo_286160

-- Problem: mo-286160
-- Upstream: formal-conjectures statements/mo-286160.lean (declaration OMA.S_mo_286160.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Case split on the sign of h; clip is the identity on [-1, 1] and constant outside.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨h1, h2⟩ := abs_lt.mp hh
  unfold OMA.S_mo_286160.clip OMA.S_mo_286160.clipSlope
  simp only [min_def, max_def]
  constructor <;> split_ifs <;> linarith
