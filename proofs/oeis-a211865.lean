import OMAStatements.S_oeis_a211865

-- Problem: A211865: Arises in computing maximum information a Boolean function can reveal about noisy inputs.
-- Upstream: formal-conjectures statements/oeis-a211865.lean:0 (declaration OMA.S_oeis_a211865.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a211865.main := by
  first | decide | rfl | simp | norm_num | omega | aesop | tauto
