import OMAStatements.S_mo_119611
import Mathlib

open scoped ArithmeticFunction.sigma

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hN
  interval_cases n <;> decide
