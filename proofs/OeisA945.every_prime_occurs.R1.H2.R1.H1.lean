import OMAReductions.R_OeisA945_every_prime_occurs_R1_H2_R1

open OeisA945 in
theorem a4 : a 4 = 43 := by
  have hb3 : b 3 = 42 := by simp [b]; norm_num
  show Nat.minFac (b 3 + 1) = 43
  rw [hb3]; norm_num

open OeisA945 in
theorem a5 : a 5 = 13 := by
  have hb4 : b 4 = 1806 := by simp [b]; norm_num
  show Nat.minFac (b 4 + 1) = 13
  rw [hb4]; norm_num

open OeisA945 in
theorem a6 : a 6 = 53 := by
  have hb5 : b 5 = 23478 := by simp [b]; norm_num
  show Nat.minFac (b 5 + 1) = 53
  rw [hb5]; norm_num

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1_H2_R1.H1 := by
  intro h p hp hp7
  by_cases h13 : p = 13
  · exact ⟨5, by norm_num, h13 ▸ a5⟩
  by_cases h43 : p = 43
  · exact ⟨4, by norm_num, h43 ▸ a4⟩
  by_cases h53 : p = 53
  · exact ⟨6, by norm_num, h53 ▸ a6⟩
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd; omega
    omega
  have h11 : 11 ≤ p := by
    rcases hmod with hm | hm
    · by_contra hlt; interval_cases p <;> simp_all
    · by_contra hlt; interval_cases p <;> simp_all
  obtain ⟨m, _, hm⟩ := h p hp h11 hmod h13 h43 h53
  exact ⟨m + 1, by omega, hm⟩
