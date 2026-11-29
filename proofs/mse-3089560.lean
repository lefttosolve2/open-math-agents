import OMAStatements.S_mse_3089560
import Mathlib

open OMA.S_mse_3089560 in
theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [label]
    split_ifs <;> omega
  · intro i j hi hj h
    simp only [label] at h
    split_ifs at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · exact ⟨2 * v, h, by simp only [label]; split_ifs <;> omega⟩
    · exact ⟨2 * (n - v) + 1, by omega, by simp only [label]; split_ifs <;> omega⟩
  · intro i hi
    simp only [label]
    split_ifs <;> omega
