import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H1 := by
  intro a c σ S hS hbal p hpS
  have hp_prime : p.Prime := (hS p hpS).1
  have hp_odd : Odd p := (hS p hpS).2
  have hdvd_rhs : p ∣ (2 * (2 ^ a * c)) * (∏ q ∈ S, q) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
  rw [← hbal] at hdvd_rhs
  rcases hp_prime.dvd_mul.mp hdvd_rhs with hleft | hprod
  · rcases hp_prime.dvd_mul.mp hleft with hseed | hcore
    · exact Or.inl hseed
    · exact Or.inr (Or.inl hcore)
  · right; right
    obtain ⟨t, htS, hpt⟩ := (hp_prime.prime.dvd_finsetProd_iff (fun q => 1 + q)).mp hprod
    refine ⟨t, htS, ?_, hpt⟩
    obtain ⟨k, hk⟩ := hpt
    have ht_odd : Odd t := (hS t htS).2
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨m, hm⟩ := hp_odd
        obtain ⟨n, hn⟩ := ht_odd
        omega
      · have hk2 : 2 ≤ k := by omega
        nlinarith
