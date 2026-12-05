import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib
-- Adapted from the accepted proof proofs/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3.H1.lean (identical hypothesis text).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro T C G hG hC
  refine ⟨Finset.range T \ G, Finset.sdiff_subset, ?_, ?_⟩
  · have hcard : (Finset.range T \ G).card = T - G.card := by
      rw [Finset.card_sdiff_of_subset hG, Finset.card_range]
    have hle : G.card ≤ T := by
      simpa [Finset.card_range] using Finset.card_le_card hG
    omega
  · intro t ht hnotE
    by_contra hnotG
    exact hnotE (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, hnotG⟩)
