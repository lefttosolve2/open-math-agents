import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hET hlt
  have h := Finset.card_sdiff_add_card_eq_card hET
  rw [Finset.card_range] at h
  omega
