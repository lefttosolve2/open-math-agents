import OMAStatements.S_mo_324503
import Mathlib

open OMA.S_mo_324503

set_option maxHeartbeats 20000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n hn hN
  interval_cases n <;>
    norm_num [SPP, TSPP, TSSCPP2, Finset.prod_Icc_succ_top,
      Finset.prod_Icc_succ_top]
