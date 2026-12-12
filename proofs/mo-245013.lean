import OMAStatements.S_mo_245013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun p h => h.2, ⟨(0, 1), ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  intro p h
  refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), h, h, ?_, ?_, ?_⟩
  · intro e
    have := congrArg Prod.fst e
    simp only at this
    linarith
  · simp only
    ring
  · simp only
    ring
