import OMAReductions.R_oeis_a085044_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a085044_R1_H3_R1.H2 :=
  fun d c m hd hc hdc h => OMA.R_oeis_a085044_R1.lift d c m hd hc hdc h
