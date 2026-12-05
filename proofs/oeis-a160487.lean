import OMAStatements.S_oeis_a160487

-- Problem: A160487: The Lambda triangle.
-- Upstream: formal-conjectures statements/oeis-a160487.lean:0 (declaration OMA.S_oeis_a160487.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a160487.main := by
  first | decide | rfl | simp | norm_num | omega | aesop | tauto
