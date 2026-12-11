import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H2 := by
  intro D k a T _ _ hT hbal p hp r hr hr3 hrdvd
  have hprod : r ∣ 2 ^ (a + 1 - k) * D * (∏ s ∈ T, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (dvd_trans hrdvd (Finset.dvd_prod_of_mem _ hp)) _
  have hr2 : ¬ r ∣ 2 ^ (a + 1 - k) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h); omega
  rcases hr.dvd_mul.mp hprod with h2D | hTp
  · rcases hr.dvd_mul.mp h2D with h2 | hD
    · exact absurd h2 hr2
    · exact Or.inl hD
  · obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hTp
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hT s hs).1).mp hrs) ▸ hs)
