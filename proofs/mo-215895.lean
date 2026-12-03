import OMAStatements.S_mo_215895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges h
  refine ⟨fun i => i % 2, fun i => Nat.mod_two_eq_zero_or_one i, fun e he => ?_⟩
  obtain ⟨i, rfl⟩ := h e he
  exact ⟨i, by simp, i + 1, by simp, by show i % 2 ≠ (i + 1) % 2; omega⟩
