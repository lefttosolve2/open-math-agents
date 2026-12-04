import OMAStatements.S_mo_180963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    rw [this]
    generalize k ^ 2 = m
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
    rw [this]
    generalize k ^ 2 + k = m
    omega
