import OMAStatements.S_mo_217402

-- Problem: How can I include irreducibility in a Groebner basis calculation?
-- Upstream: formal-conjectures statements/mo-217402.lean:0 (declaration OMA.S_mo_217402.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hqf hnf hqn
  have hmnf : IsCoprime (q * n) f := hqf.mul_left hnf
  rw [hqn] at hmnf
  exact hmnf.isUnit_of_dvd' (dvd_mul_left f m) dvd_rfl

