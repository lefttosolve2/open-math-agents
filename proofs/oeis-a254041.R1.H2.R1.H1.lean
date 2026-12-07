import OMAReductions.R_oeis_a254041_R1_H2_R1

/-!
# oeis-a254041.R1.H2.R1.H1

The reduction file itself proves this hypothesis as `H1_holds`
(finite slab `300 < n ≤ 450`).
-/

theorem OMA.solution : OMA.R_oeis_a254041_R1_H2_R1.H1 :=
  OMA.R_oeis_a254041_R1_H2_R1.H1_holds
