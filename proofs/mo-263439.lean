import OMAStatements.S_mo_263439
import Mathlib

open OMA.S_mo_263439


theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hS.isBounded
  exact ⟨C, fun x hx n => hC _ (S.pow_mem hx n)⟩
