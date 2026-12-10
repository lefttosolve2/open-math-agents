import OMAStatements.S_mo_245013
import Mathlib

open OMA.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun p hp => hp.2, ⟨(0, 1), ⟨by norm_num, le_refl _⟩, rfl⟩, ?_⟩
  intro p hp
  refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), hp, hp, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    simp at this
    linarith
  · simp only
    ring
  · simp only
    ring
