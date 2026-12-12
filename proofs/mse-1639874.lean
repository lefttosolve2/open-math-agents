import OMAStatements.S_mse_1639874
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1639874.main := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [e]
  constructor <;> nlinarith
