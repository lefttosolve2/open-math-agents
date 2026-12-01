import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R1
import Mathlib

open WilsonPrime

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1.H1 := by
  intro h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h (hfin.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at hle
  omega
