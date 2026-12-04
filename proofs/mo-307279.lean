import OMAStatements.S_mo_307279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, fun v hv => ρ.averageMap_id v hv⟩
