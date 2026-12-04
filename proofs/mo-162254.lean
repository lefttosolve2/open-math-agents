import OMAStatements.S_mo_162254
import Mathlib

open OMA.S_mo_162254 in
theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, jumpX, h10]
  · intro i
    fin_cases i <;>
      simp [jumpX, jumpK₁, jumpK₂, terminalV₁, terminalV₂, h10] <;> norm_num
  · simp [Fin.sum_univ_two, jumpX, jumpK₁, terminalV₁, h10]
    norm_num
  · simp [Fin.sum_univ_two, jumpX, jumpK₂, terminalV₂, h10]
    norm_num
  · intro i
    fin_cases i <;>
      simp [jumpX, jumpK₁, jumpK₂, terminalV₁, terminalV₂, h10] <;> norm_num
