import OMAStatements.S_mo_297758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z] <;>
      first
        | ring1
        | linear_combination (-4 : ℂ) * Complex.I_sq
        | linear_combination (4 : ℂ) * Complex.I_sq
