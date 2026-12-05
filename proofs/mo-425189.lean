import OMAStatements.S_mo_425189

-- Problem: A path with zero increments and positive area
-- Upstream: formal-conjectures statements/mo-425189.lean:0 (declaration OMA.S_mo_425189.main)
-- Credit: @zhoubobby (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n _ t
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]

