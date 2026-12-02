-- Source: reductions/Erdos128.erdos_128.R1.H2.R1.H2.R1.lean by @ashnewmanjones (Apache-2.0).
import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2

/-! Counting the neighbors of a vertex by filtering the finite vertex set. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 :=
  fun _ _ _ G _ v ↦ OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1.ncard_neighborSet_eq_card_filter G v
