import OMAStatements.S_mo_119611
import Mathlib
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hle
  interval_cases n <;> decide +kernel
