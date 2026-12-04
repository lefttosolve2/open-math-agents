import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2
import Mathlib

/-!
Twice the number of edges of the induced graph on `S` is the sum over `S` of the internal
filter cardinalities. This is the lemma `two_mul_induce_edgeSet_ncard` of the accepted parent
reduction.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R2.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G S
