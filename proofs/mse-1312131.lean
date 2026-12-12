import OMAStatements.S_mse_1312131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1312131.main := by
  refine ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three] at this <;> norm_num at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
