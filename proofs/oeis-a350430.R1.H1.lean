import OMAReductions.R_oeis_a350430_R1

/-! Step `oeis-a350430.R1.H1`: `reps N = 0` for every `N ≤ 6`.  The set `{1, …, N}` has fewer than
six elements for `N < 6`, and for `N = 6` its only six-element subset `{1, …, 6}` has sixth-power
sum `67171 ≠ 46656 = 6^6`. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a350430_R1.H1 := by
  intro N hN
  interval_cases N <;> decide