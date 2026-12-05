import OMAReductions.R_OeisA945_every_prime_occurs_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1_H2_R1.H1 := by
  intro h p hp hp7
  have h2 : ¬ 2 ∣ p := by
    intro hdiv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hdiv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv
    omega
  have hmod2 : p % 2 ≠ 0 := by
    intro h0
    exact h2 (Nat.dvd_of_mod_eq_zero h0)
  have hmod3 : p % 3 ≠ 0 := by
    intro h0
    exact h3 (Nat.dvd_of_mod_eq_zero h0)
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have h11 : 11 ≤ p := by omega
  by_cases h13 : p = 13
  · exact ⟨5, by omega, h13 ▸ OeisA945.a_5⟩
  by_cases h43 : p = 43
  · exact ⟨4, by omega, h43 ▸ OeisA945.a_4⟩
  by_cases h53 : p = 53
  · exact ⟨6, by omega, h53 ▸ OeisA945.a_6⟩
  obtain ⟨m, _, hmin⟩ := h p hp h11 hmod6 h13 h43 h53
  exact ⟨m + 1, by omega, hmin⟩
