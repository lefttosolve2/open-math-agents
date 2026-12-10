import OMAReductions.R_oeis_a278834_R1

/-! Step `oeis-a278834.R1.H1`: `v n ≤ 92` for every `n ≤ 25`, where
`v n = (digit sum of the n-th Fibonacci number) - n`.  A finite check over 26 values. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  interval_cases n <;> decide