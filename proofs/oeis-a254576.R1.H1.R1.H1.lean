import OMAReductions.R_oeis_a254576_R1_H1_R1

/-! Consecutive integers cannot both be multiples of three. -/

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1.H1 := by
  intro p hp _ hdiv heq
  have hp₂ := hp.two_le
  omega
