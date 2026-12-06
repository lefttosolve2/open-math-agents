import OMAReductions.R_oeis_a389860_R1_H1_R1

-- Credit: @manolosake

/- A totient congruent to four modulo eight cannot have a nonempty
   fibre contained entirely in the multiples of four. -/

private lemma four_times_totient {k u : ℕ} (hk : k % 8 = 4)
    (h : k = 4 * u.totient) : k = 4 := by
  have hu : u ≤ 2 := by
    by_contra! hbig
    obtain ⟨v, hv⟩ := Nat.totient_even hbig
    omega
  interval_cases u <;> norm_num [show Nat.totient 2 = 1 by decide] at h <;> omega

private lemma replace_multiple {k m : ℕ} (hk : k % 8 = 4)
    (h : (4 * m).totient = k) : ∃ x : ℕ, 0 < x ∧ x.totient = k ∧ ¬ 4 ∣ x := by
  by_cases h4 : k = 4
  · rw [h4]
    exact ⟨5, by decide, by decide, by decide⟩
  have he : ¬ 2 ∣ m := by
    rintro ⟨u, rfl⟩
    have hu : ¬ 2 ∣ u := by
      rintro ⟨v, rfl⟩
      have hd := Nat.totient_dvd_of_dvd
        (show 16 ∣ 4 * (2 * (2 * v)) from ⟨v, by ring⟩)
      rw [h, show Nat.totient 16 = 8 by decide] at hd
      omega
    have hc : Nat.Coprime 8 u := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left 3
    rw [show 4 * (2 * u) = 8 * u by ring, Nat.totient_mul hc,
      show Nat.totient 8 = 4 by decide] at h
    exact h4 (four_times_totient hk h.symm)
  have hc : Nat.Coprime 4 m := (Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left 2
  have hv := h
  rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide] at hv
  by_cases h3 : 3 ∣ m
  · obtain ⟨u, rfl⟩ := h3
    have hu : 3 ∣ u := by
      by_contra hnu
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) hnu] at hv
      exact h4 (four_times_totient (u := u) hk (by omega))
    have h7 : ¬ 7 ∣ u := by
      rintro ⟨v, rfl⟩
      have hd := Nat.totient_dvd_of_dvd
        (show 84 ∣ 4 * (3 * (7 * v)) from ⟨v, by ring⟩)
      rw [h, show Nat.totient 84 = 24 by decide] at hd
      omega
    rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) hu] at hv
    refine ⟨7 * u, by omega, ?_, by omega⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7]
    omega
  · refine ⟨3 * m, by omega, ?_, by omega⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h3]
    omega

theorem OMA.solution : OMA.R_oeis_a389860_R1_H1_R1.H2 := by
  intro k hk s hs hne hall
  obtain ⟨t, ht⟩ := hne
  have h := ((hs t).mp ht).2
  obtain ⟨m, rfl⟩ := hall t ht
  obtain ⟨x, hx, hxk, hx4⟩ := replace_multiple hk h
  exact (hx4 (hall x ((hs x).mpr ⟨hx, hxk⟩))).elim
