import OMAStatements.S_mo_215895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges h
  refine ⟨fun i => i % 2, fun i => by show i % 2 = 0 ∨ i % 2 = 1; omega, ?_⟩
  intro e he
  obtain ⟨i, rfl⟩ := h e he
  exact ⟨i, by simp, i + 1, by simp, by show i % 2 ≠ (i + 1) % 2; omega⟩
