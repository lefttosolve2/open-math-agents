import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_R1
import Mathlib

theorem OMA.proth_bridge_helper (S : Set ℕ)
    (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) : S.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have hle : (S ∩ Set.Iio N).ncard ≤ S.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H1 := by
  unfold OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H1
  intro h
  exact OMA.proth_bridge_helper _ h
