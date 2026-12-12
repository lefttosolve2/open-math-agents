import OMAStatements.S_mo_352095
import Mathlib

open OMA.S_mo_352095

theorem m352095_a2 : labelled 2 axisSide = 8 * (Nat.choose 2 2) ^ 2 := by decide +kernel
theorem m352095_d2 : 12 * labelled 2 diagSide = 8 * (2 * (2 - 1) ^ 2 * (2 - 2)) := by decide +kernel
theorem m352095_a3 : labelled 3 axisSide = 8 * (Nat.choose 3 2) ^ 2 := by decide +kernel
theorem m352095_d3 : 12 * labelled 3 diagSide = 8 * (3 * (3 - 1) ^ 2 * (3 - 2)) := by decide +kernel
theorem m352095_a4 : labelled 4 axisSide = 8 * (Nat.choose 4 2) ^ 2 := by decide +kernel
theorem m352095_d4 : 12 * labelled 4 diagSide = 8 * (4 * (4 - 1) ^ 2 * (4 - 2)) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · exact ⟨m352095_a2, m352095_d2⟩
  · exact ⟨m352095_a3, m352095_d3⟩
  · exact ⟨m352095_a4, m352095_d4⟩
