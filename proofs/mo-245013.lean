import OMAStatements.S_mo_245013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun p hp => hp.2, ⟨(0, 1), ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
  intro p hp
  refine ⟨(p.1 + 1, p.2), (p.1 - 1, p.2), hp, hp, ?_, by ring, by ring⟩
  intro h
  have := congrArg Prod.fst h
  simp at this
  linarith
