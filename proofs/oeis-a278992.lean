import OMAStatements.S_oeis_a278992

theorem OMA.solution : type_of% @OMA.S_oeis_a278992.main := by
  intro n hn hN
  interval_cases n <;> decide +kernel