import OMAStatements.S_mse_330661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_330661.main := by
  apply StrictMono.injective
  intro a b hab
  have h1 := Real.exp_lt_exp.mpr hab
  have h2 := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  show Real.exp a - Real.exp (-a) < Real.exp b - Real.exp (-b)
  linarith
