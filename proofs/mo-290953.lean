import OMAStatements.S_mo_290953

-- Problem: mo-290953
-- Upstream: formal-conjectures statements/mo-290953.lean (declaration OMA.S_mo_290953.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A convex combination of probability vectors is one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq hrs hqs i
  refine ⟨fun j => add_nonneg (mul_nonneg h0 (hr j)) (mul_nonneg (by linarith) (hq i j)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrs, hqs]
  ring
