import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2
-- Credit: @jnmg2014

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H2 := by
  intro D k a T _ _ hT hbal p hp r hr hr3 hrp
  have hdvd : r ∣ 2 ^ (a + 1 - k) * D * (∏ q ∈ T, q) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (hrp.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hp)) _
  rcases hr.dvd_mul.mp hdvd with h1 | h2
  · rcases hr.dvd_mul.mp h1 with hpow | hD
    · exfalso
      have h2r : r ∣ 2 := hr.dvd_of_dvd_pow hpow
      have hle : r ≤ 2 := Nat.le_of_dvd (by decide) h2r
      omega
    · exact Or.inl hD
  · right
    obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff _).mp h2
    have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr (hT q hqT).1).mp hrq
    exact heq ▸ hqT
