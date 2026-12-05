import OMAStatements.S_mo_180963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have e : (2 * m) ^ 2 + 1 = 4 * (m * m) + 1 := by ring
    rw [e]
    omega
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have e : (2 * m + 1) ^ 2 + 1 = 4 * (m * m + m) + 2 := by ring
    rw [e]
    omega
