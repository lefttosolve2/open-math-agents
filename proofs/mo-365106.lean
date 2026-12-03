import OMAStatements.S_mo_365106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    intro h
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 0) h
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ] at he
    change (1 : ℚ) = 0 at he
    exact one_ne_zero he
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
