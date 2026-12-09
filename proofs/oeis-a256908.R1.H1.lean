import OMAReductions.R_oeis_a256908_R1
import Mathlib

open Filter Asymptotics OMA.S_oeis_a256908

theorem OMA.solution : OMA.R_oeis_a256908_R1.H1 := by
  unfold OMA.R_oeis_a256908_R1.H1
  intro h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h ((({n : ℕ | 1 ≤ n ∧ a n = n})).ncard + 1)
  have h2 : (({n : ℕ | 1 ≤ n ∧ a n = n}) ∩ Set.Iio N).ncard ≤ (({n : ℕ | 1 ≤ n ∧ a n = n})).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega
