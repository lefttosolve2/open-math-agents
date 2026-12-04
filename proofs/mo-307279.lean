import OMAStatements.S_mo_307279
import Mathlib

-- Problem: Pushforward of structure sheaf on quotient stack
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The averaging map over the group is a projection onto the invariant vectors.

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩
