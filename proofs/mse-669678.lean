import OMAStatements.S_mse_669678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_669678.main := by
  intro a b h
  have hs : Real.sqrt (a ^ 2 + 1) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have ht : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (a ^ 2 + 1)
  set t := Real.sqrt (b ^ 2 + 1)
  have e1 : a + s = t - b := by
    linear_combination (t - b) * h - (a + s) * ht
  have e2 : b + t = s - a := by
    linear_combination (s - a) * h - (b + t) * hs
  linarith
