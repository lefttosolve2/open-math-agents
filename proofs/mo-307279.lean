import OMAStatements.S_mo_307279
import Mathlib

-- The averaging operator over the group is a projection onto the invariants:
-- Representation.averageMap with averageMap_invariant and averageMap_id.

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩
