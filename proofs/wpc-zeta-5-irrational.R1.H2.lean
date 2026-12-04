import OMAReductions.R_wpc_zeta_5_irrational_R1

-- Step wpc-zeta-5-irrational.R1.H2: hypothesis H2 of reduction wpc-zeta-5-irrational.R1
-- The reduction file already proves this hypothesis as `transfer_is_proved`.

theorem OMA.solution : OMA.R_wpc_zeta_5_irrational_R1.H2 := by
  exact OMA.R_wpc_zeta_5_irrational_R1.transfer_is_proved
