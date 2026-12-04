import OMAStatements.S_mo_337202

-- Problem: What is the connection between $\mathrm{AdS}_2$ and the hyperbolic plane $\mathbb{H}^2$?
-- Upstream: formal-conjectures statements/mo-337202.lean:0 (declaration OMA.S_mo_337202.main)
-- Credit: @akeybl (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have h4 : c * d = a * b := by linarith
  have h5 : (c * d) ^ 2 = (a * b) ^ 2 := by rw [h4]
  have h6 : c ^ 2 = 1 + a ^ 2 := by linarith
  have h7 : d ^ 2 = 1 + b ^ 2 := by linarith
  have h8 : (c * d) ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) := by rw [mul_pow, h6, h7]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]
