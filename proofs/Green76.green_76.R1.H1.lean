import OMAReductions.R_Green76_green_76_R1
import Mathlib

/-!
Without the size bound the selection can be the whole set: a box containing at least 1000 points
of `A` contains in particular one point of `A`.
-/

theorem OMA.solution : OMA.R_Green76_green_76_R1.H1 := by
  intro A
  refine ⟨A, fun a b h => ?_⟩
  have hpos : 0 < (A.filter fun p => p ∈ Set.Icc a b).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2⟩
