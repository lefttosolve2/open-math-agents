import OMAReductions.R_oeis_a257348_R1

/-! Step `oeis-a257348.R1.H1`: the `sigma`-trajectories of `2` and `5` are disjoint for the first
eight iterates (`i, j ≤ 7`).  Each iterate stays below `1200`, so every case is a finite
computation. -/

theorem OMA.solution : OMA.R_oeis_a257348_R1.H1 := by
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> decide