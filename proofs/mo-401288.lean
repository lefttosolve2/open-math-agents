import OMAStatements.S_mo_401288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  · intro A hA
    have h11 : A 1 1 = -A 0 0 := by
      rw [Matrix.trace_fin_two] at hA
      linear_combination hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, h11]
