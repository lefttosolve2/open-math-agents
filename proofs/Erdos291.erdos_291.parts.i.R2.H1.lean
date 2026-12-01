import OMAReductions.R_Erdos291_erdos_291_parts_i_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R2.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h (hfin.toFinset.card + 1)
  have h1 := hN.trans (Set.ncard_le_ncard Set.inter_subset_left hfin)
  rw [Set.ncard_eq_toFinset_card _ hfin] at h1
  omega
