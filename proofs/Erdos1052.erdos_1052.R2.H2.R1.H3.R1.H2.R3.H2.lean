import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T hD ha hT h p hp r hr hr3 hrd
  have h1 : r ∣ (2 ^ a + 1) * ∏ p ∈ T, (1 + p) :=
    hrd.trans ((Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ _))
  rw [h] at h1
  rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
  · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3); omega
    · exact Or.inl h3
  · obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h2
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (hT q hq).1).1 hqd ▸ hq)
