import OMAStatements.S_mo_221131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221131.main := by
  intro S _ v w x y _ hxy
  rw [Prod.mk_le_mk, OrderDual.toDual_le_toDual, Set.Icc_subset_Icc_iff hxy]
