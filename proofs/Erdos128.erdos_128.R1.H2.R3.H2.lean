import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3
import Mathlib

/-!
Twice the number of edges of the induced graph on `S` is the sum over `S` of the internal
filter cardinalities. This is the lemma `two_mul_induce` of the accepted parent reduction.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S
