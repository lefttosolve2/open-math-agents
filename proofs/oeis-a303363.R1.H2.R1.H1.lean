import OMAReductions.R_oeis_a303363_R1_H2_R1

/-!
# Proof of `oeis-a303363.R1.H2.R1.H1`

Proves `OMA.R_oeis_a303363_R1_H2_R1.H1` (`0 < a n` for every `41 < n ≤ 130`). The parent reduction
file already carries the explicit verified witness table and exposes it as
`OMA.R_oeis_a303363_R1_H2_R1.H1_holds`; credit for the witness table belongs to the author of the
parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a303363_R1_H2_R1.H1 :=
  OMA.R_oeis_a303363_R1_H2_R1.H1_holds
