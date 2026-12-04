import OMAStatements.S_mo_29586
import Mathlib

-- Problem: mo-29586, the kernel of the graph Laplacian consists of the functions constant on components
-- Upstream: formal-conjectures statements/mo-29586.lean:0 (declaration OMA.S_mo_29586.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  exact SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G
