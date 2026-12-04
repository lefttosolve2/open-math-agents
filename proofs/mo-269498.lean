import OMAStatements.S_mo_269498

-- Problem: Lower bound for order of matrix modulo $n$
-- Upstream: formal-conjectures statements/mo-269498.lean:0 (declaration OMA.S_mo_269498.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨by simp, by simp [Matrix.trace_one], fun n => orderOf_one⟩
