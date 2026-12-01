import OMAReductions.R_OeisA81091_conjectureA81091_R2
import Mathlib

-- READY step OeisA81091.conjectureA81091.R2.H1 | PR 119150 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2.H1 := by
  intro h hS
  rcases h (hS.toFinset.card + 1) with ⟨N, hN⟩
  have := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hS
  rw [Set.ncard_eq_toFinset_card _ hS] at this
  omega
