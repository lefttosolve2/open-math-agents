import OMAStatements.S_mo_150238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun b => ⟨max 0 (1 - b), le_max_left _ _, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [OMA.S_mo_150238.N]
  · simp only [OMA.S_mo_150238.N, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    have := le_max_right 0 (1 - b)
    linarith
