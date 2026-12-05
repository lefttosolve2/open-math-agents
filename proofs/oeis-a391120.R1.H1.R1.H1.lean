import OMAReductions.R_oeis_a391120_R1_H1_R1

/-! The three-digit residue table for the decimal digit 9 in powers.
All 1000 suffixes, 12 possible exponents and three positions are finite. -/

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a391120_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a391120_R1_H1_R1.H1
  decide +kernel
