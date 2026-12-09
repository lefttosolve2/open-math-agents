import OMAStatements.S_mo_119611

open OMA.S_mo_119611
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hn300
  interval_cases n <;> decide
