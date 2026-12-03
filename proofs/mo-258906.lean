import OMAStatements.S_mo_258906

-- Problem: General solution of the Multiplicative symmetry equation $f(xf(y))=f(f(x)y)$ in nonabelian groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_258906.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  rw [map_mul, map_mul, hid, hid]
