import OMAStatements.S_mo_482623

open OMA.S_mo_482623

theorem OMA.solution : type_of% @OMA.S_mo_482623.main := by
  intro n
  by_cases hn : Squarefree n
  · simp [ArithmeticFunction.moebius, hn]
  · simp [ArithmeticFunction.moebius, hn]
