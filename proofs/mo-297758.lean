import OMAStatements.S_mo_297758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z] <;>
      first
        | done
        | ring1
        | linear_combination (2 : ℂ) * Complex.I_mul_I
        | linear_combination (-2 : ℂ) * Complex.I_mul_I
        | linear_combination (4 : ℂ) * Complex.I_mul_I
        | linear_combination (-4 : ℂ) * Complex.I_mul_I
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z] <;>
      first
        | done
        | ring1
        | linear_combination (2 : ℂ) * Complex.I_mul_I
        | linear_combination (-2 : ℂ) * Complex.I_mul_I
        | linear_combination (4 : ℂ) * Complex.I_mul_I
        | linear_combination (-4 : ℂ) * Complex.I_mul_I
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z] <;>
      first
        | done
        | ring1
        | linear_combination (2 : ℂ) * Complex.I_mul_I
        | linear_combination (-2 : ℂ) * Complex.I_mul_I
        | linear_combination (4 : ℂ) * Complex.I_mul_I
        | linear_combination (-4 : ℂ) * Complex.I_mul_I
