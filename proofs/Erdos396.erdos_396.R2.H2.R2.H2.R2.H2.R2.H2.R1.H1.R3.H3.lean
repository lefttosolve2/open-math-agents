import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H3 := by
  intro T C E hsub hlt
  have hinter : E ∩ range T = E := inter_eq_left.mpr hsub
  have hcard : (range T \ E).card = T - E.card := by
    rw [card_sdiff, card_range, hinter]
  omega
