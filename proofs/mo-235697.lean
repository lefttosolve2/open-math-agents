import OMAStatements.S_mo_235697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro c r h1 h2
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    linarith [a1.1, a2.2]
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num
