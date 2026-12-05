import OMAStatements.S_mo_307279
import Mathlib

/-!
The averaging map `v ↦ (1/|G|) ∑ g, ρ g v` lands in the invariants and fixes invariant
vectors; Mathlib provides it as `Representation.averageMap`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩
