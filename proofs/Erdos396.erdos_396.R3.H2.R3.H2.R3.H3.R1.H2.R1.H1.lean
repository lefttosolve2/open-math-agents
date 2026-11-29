import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H1
-- Credit: @dogaozden

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro k k' n hk h p hp
  refine le_trans ?_ (h p hp)
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_range] at hi ⊢
  omega

