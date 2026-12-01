import OMAReductions.R_oeis_a372485_R1

/-!
# Proof of `oeis-a372485.R1.H1`

Exact geometric-sample representation of the A372422 single-survivor probabilities `p n`.
-/

-- Credit: @minimumnz (OMA.R_oeis_a372485_R1.success_law)
theorem OMA.solution : OMA.R_oeis_a372485_R1.H1 :=
  OMA.R_oeis_a372485_R1.success_law
