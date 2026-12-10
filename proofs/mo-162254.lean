import OMAStatements.S_mo_162254
import Mathlib

open OMA.S_mo_162254

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, jumpX]
  · intro i
    fin_cases i <;>
      simp [jumpX, jumpK₁, jumpK₂,
        terminalV₁, terminalV₂] <;> norm_num
  · simp [Fin.sum_univ_two, jumpX, jumpK₁,
      terminalV₁] <;> norm_num
  · simp [Fin.sum_univ_two, jumpX, jumpK₂,
      terminalV₂] <;> norm_num
  · intro i
    fin_cases i <;>
      simp [jumpX, jumpK₁, jumpK₂,
        terminalV₁, terminalV₂] <;> norm_num
