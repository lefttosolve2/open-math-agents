import OMAStatements.S_mse_716114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_716114.main := by
  intro α S T hS hT
  apply le_antisymm
  · calc Cardinal.mk ↥(S ∪ T) ≤ Cardinal.mk S + Cardinal.mk T := Cardinal.mk_union_le S T
      _ = Cardinal.continuum := by rw [hS, hT, Cardinal.continuum_add_self]
  · rw [← hS]
    exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
