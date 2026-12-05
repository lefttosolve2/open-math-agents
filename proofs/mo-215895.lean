import OMAStatements.S_mo_215895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges h
  refine ⟨fun i => i % 2, ?_, ?_⟩
  · intro i
    dsimp
    omega
  · intro e he
    obtain ⟨i, rfl⟩ := h e he
    refine ⟨i, by simp, i + 1, by simp, ?_⟩
    dsimp
    omega
