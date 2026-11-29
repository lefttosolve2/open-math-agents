import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

/-!
Step `Erdos396.erdos_396.R2.H2.R3.H2.R1.H1`:
if `E ⊆ range T` and `E.card + m < T`, then `m < (range T \ E).card`.
-/

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @HerbertResearcher

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hE hm
  rw [Finset.card_sdiff_of_subset hE, Finset.card_range]
  omega
