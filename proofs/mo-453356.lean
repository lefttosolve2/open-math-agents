import OMAStatements.S_mo_453356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by tauto
    refine ⟨-1 / b, 0, ?_⟩
    field_simp
    simp [ha]
  · refine ⟨0, 1 / a, ?_⟩
    field_simp
    ring
