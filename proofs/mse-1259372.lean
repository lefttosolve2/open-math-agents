import OMAStatements.S_mse_1259372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1259372.main := by
  constructor
  · intro a b c h
    nlinarith [sq_nonneg (a + b + c)]
  · have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0, ?_, ?_⟩
    · linear_combination hs / 2
    · linear_combination (-1 / 4) * hs
