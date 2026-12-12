import OMAReductions.R_oeis_a284027_R2_H1_R1

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

-- Only three updates are needed beyond the verified generation-22 grid.
theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1.H1 := by
  change cell 782 (22 + 1 + 1 + 1) 2 1 = true
  simp only [cell_succ (22 + 1 + 1), cell_succ (22 + 1), cell_succ 22,
    cell_eq_gridVal 22 (by decide)]
  decide +kernel
