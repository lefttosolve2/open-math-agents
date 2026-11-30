import OMAStatements.S_mo_294241

-- Problem: Homogeneous linear and quadratic inequalities
-- Upstream: formal-conjectures statements/mo-294241.lean:0 (declaration OMA.S_mo_294241.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  intro a b c u v x y t ht h1 h2
  constructor
  · have h := mul_nonneg ht h1
    nlinarith [h]
  · have h := mul_nonneg (mul_nonneg ht ht) h2
    nlinarith [h]

