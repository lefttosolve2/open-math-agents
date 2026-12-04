import OMAStatements.S_mo_128108

-- Problem: A hypersurface in the Grassmannian of endomorphisms.
-- Upstream: formal-conjectures statements/mo-128108.lean:0 (declaration OMA.S_mo_128108.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_smul_comm, sub_smul, smul_sub]
  rw [mul_comm c a, mul_comm d b, mul_comm c b, mul_comm d a]
  abel
