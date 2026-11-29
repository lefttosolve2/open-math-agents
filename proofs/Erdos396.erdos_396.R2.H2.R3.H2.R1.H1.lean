import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib.Data.Finset.Card

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1
-- Credit: @BobAlex1234
-- If E sits inside range T and E.card + m is still below T, then m is below the complement.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hsub hlt
  have hcard : (Finset.range T \ E).card = T - E.card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
  rw [hcard]
  have hle : E.card ≤ T := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  omega
