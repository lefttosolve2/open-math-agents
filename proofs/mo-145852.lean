import OMAStatements.S_mo_145852
import Mathlib

open OMA.S_mo_145852


theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => by rw [sub_add_cancel, one_div, inv_inv], ?_⟩
  refine forall_congr' fun i => ?_
  rw [sub_nonneg, one_le_div (hx i)]
