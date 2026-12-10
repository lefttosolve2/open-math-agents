import OMAStatements.S_mo_353368

open OMA.S_mo_353368

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_353368.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    nlinarith
