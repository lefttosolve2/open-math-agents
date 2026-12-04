import OMAStatements.S_oeis_a286940

-- Problem: A286940: Length of the word appended at the n-th step when trying to construct the earliest infinite cubefree word A282317 by appending the
-- Upstream: formal-conjectures statements/oeis-a286940.lean:0 (declaration OMA.S_oeis_a286940.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a286940.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
