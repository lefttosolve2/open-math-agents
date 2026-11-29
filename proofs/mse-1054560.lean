import OMAStatements.S_mse_1054560

theorem OMA.solution : type_of% @OMA.S_mse_1054560.main := by
  constructor
  · intro p hp
    by_cases h : p = 7
    · subst p
      exact ⟨1, by decide, by decide⟩
    · refine ⟨0, ?_, ?_⟩
      · simpa using hp.not_dvd_one
      · simpa using fun hd : p ∣ 7 => h ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1 hd)
  · intro h B
    obtain ⟨t,ht,h1,h7⟩ := h B
    have ht0 : 0 < t := by omega
    refine ⟨30*t+1, by omega, h1, by simpa [Nat.add_assoc] using h7, ?_, ?_⟩
    · intro hp
      have hd : 3 ∣ 30*t+1+2 := ⟨10*t+1, by omega⟩
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
    · intro hp
      have hd : 5 ∣ 30*t+1+4 := ⟨6*t+1, by omega⟩
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega