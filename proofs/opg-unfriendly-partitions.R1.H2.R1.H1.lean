import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1
-- Step opg-unfriendly-partitions.R1.H2.R1.H1: hypothesis H1 of reduction opg-unfriendly-partitions.R1.H2.R1
-- Credit: @ehsanmok
-- Locally finite case. Reuses the compactness lemma locally_finite_unfriendly
-- stated and proved in the reduction file (by jjbaloo2023).
theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H1 := by
  intro V _ _ G hG
  exact OMA.R_opg_unfriendly_partitions_R1_H2_R1.locally_finite_unfriendly V G hG
