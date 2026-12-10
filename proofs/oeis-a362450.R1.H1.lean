import OMAReductions.R_oeis_a362450_R1

/-! Step `oeis-a362450.R1.H1`: the first entries `T n 0` of the Gilbreath array of the divisor
function are at most `1` for `n ≤ 8`.  The array is a finite difference table, so the first nine
rows are a finite computation. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  interval_cases n <;> decide