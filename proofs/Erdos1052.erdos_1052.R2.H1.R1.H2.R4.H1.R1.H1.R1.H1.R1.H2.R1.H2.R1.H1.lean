import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n q hn
  dsimp only
  intro _ hR _ _ _ _ _ _ _ p hp hq
  have hp' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have hd : p ∣ ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) := by
    rw [← sum_udiv_eq_prod hn.2.ne', (sum_udiv_of_isUnitaryPerfect hn).2]
    exact dvd_mul_of_dvd_right hp'.2.1 2
  obtain ⟨t, ht, hdiv⟩ := (hp'.1.prime.dvd_finsetProd_iff _).mp hd
  by_cases ht2 : t = 2
  · subst t
    exact Or.inl (by simpa only [Nat.add_comm 1] using hdiv)
  by_cases ht1 : n.factorization t = 1
  · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨ht, ht2, ht1⟩,
      by simpa only [ht1, pow_one, Nat.add_comm 1] using hdiv⟩
  have htR : t ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1) :=
    Finset.mem_filter.mpr ⟨ht, ht2, ht1⟩
  rw [hR, Finset.mem_singleton] at htR
  subst t
  exact (hq hdiv).elim
