import OMAStatements.S_mo_324503
import Mathlib

open OMA.S_mo_324503

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n h1 h6
  interval_cases n <;>
    simp [SPP, TSPP, TSSCPP2, Finset.prod_Icc_succ_top, Finset.Icc_self] <;> norm_num
