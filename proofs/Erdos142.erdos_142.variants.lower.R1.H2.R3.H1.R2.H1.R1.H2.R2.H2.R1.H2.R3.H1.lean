import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3

-- Both estimates and their composition are due to drdedge in the imported reduction.
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro k p M hk hp hpM E hfree
  calc
    E.card ≤ r k p := cyclic_card_le_r k p hk hp hfree
    _ ≤ 2 * r k M := dyadic_submult k M p hk hpM
