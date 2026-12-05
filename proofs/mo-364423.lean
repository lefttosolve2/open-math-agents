import OMAStatements.S_mo_364423

-- Problem: Invariant theory for the orthogonal group and Clifford algebras
-- Upstream: formal-conjectures statements/mo-364423.lean:0 (declaration OMA.S_mo_364423.main)
-- Credit: @gpu7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [dotProduct_mulVec, vecMul_mulVec, hA, vecMul_one]

