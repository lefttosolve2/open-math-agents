import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1
import Mathlib

/-!
# JugglerConjecture.juggler_conjecture.R2.H1.R1.H1: bounded returns exclude divergence

If the orbit returns below `B` at arbitrarily late times it cannot tend to infinity.
-/

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro hA n hn ht
  obtain ⟨B, hB⟩ := hA n hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop B)
  obtain ⟨k, hk, hle⟩ := hB K
  exact absurd (hK k hk) (not_lt.mpr hle)
