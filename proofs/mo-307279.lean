import OMAStatements.S_mo_307279
import Mathlib

open OMA.S_mo_307279


theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, fun v => ρ.averageMap_invariant v, fun v hv => ρ.averageMap_id v hv⟩
