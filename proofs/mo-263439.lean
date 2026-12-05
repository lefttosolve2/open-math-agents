import OMAStatements.S_mo_263439
import Mathlib.Analysis.Normed.Group.Bounded

theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
  exact ⟨C, fun x hx n => hC _ (S.pow_mem hx n)⟩
