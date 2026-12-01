import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1

lemma bridge (S : Set ℕ) (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) : S.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have := Set.ncard_le_ncard (Set.inter_subset_left (s := S) (t := Set.Iio N)) hfin
  omega

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1 := by
  unfold OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1
  intro h; exact bridge _ h
