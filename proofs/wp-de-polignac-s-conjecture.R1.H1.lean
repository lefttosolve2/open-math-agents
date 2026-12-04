import OMAReductions.R_wp_de_polignac_s_conjecture_R1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn heven
  obtain ⟨k, rfl⟩ := heven
  have hk1 : 1 ≤ k := by omega
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  obtain ⟨p, hpM, hpodd, hp, hpk, hmid⟩ := h k hk1 (M + 1)
  refine ⟨p, ?_, by omega⟩
  refine ⟨hp, ?_, ?_⟩
  · simpa [two_mul] using hpk
  · intro q hlt1 hlt2 hqp
    have hqgt2 : 2 < q := by
      have := hp.two_le
      omega
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h2dvd : 2 ∣ q := ⟨t, by omega⟩
      rcases hqp.eq_one_or_self_of_dvd 2 h2dvd with h21 | h2q <;> omega
    · have hqodd : q % 2 = 1 := by omega
      have hdiff_even : (q - p) % 2 = 0 := by omega
      set j := (q - p) / 2
      have hqj : q = p + 2 * j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjk : j < k := by omega
      exact hmid j hj1 hjk (hqj ▸ hqp)
