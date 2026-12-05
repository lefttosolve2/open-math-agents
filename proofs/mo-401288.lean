import OMAStatements.S_mo_401288
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, fun A hA => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [Matrix.trace, Fin.sum_univ_two] at hA
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H]
    linear_combination hA
