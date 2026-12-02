import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H2.R1.H1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1.H1 := by
  intro c a S _ ha hS b u heq hval
  have hb2 : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp_ne_two : ∀ p ∈ S, p ≠ 2 := by
    intro p hp rfl
    exact (hS 2 hp).2 hb2
  refine ⟨?_, ?_⟩
  · have hsum : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun p hp => ?_
      have hprime : p.Prime := (hS p hp).1
      have hne2 : p ≠ 2 := hp_ne_two p hp
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hne2
        · exact hodd
      have h2dvd : 2 ∣ 1 + p := by omega
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd
    omega
  · intro p hpS
    have hprime : p.Prime := (hS p hpS).1
    have hp_dvd : p ∣ u * ∏ q ∈ S, (1 + q) := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) (2 * b)
    rcases hprime.dvd_mul.mp hp_dvd with hpu | hpprod
    · exact Or.inl hpu
    · rw [hprime.prime.dvd_finsetProd_iff] at hpprod
      obtain ⟨q, hqS, hq_dvd⟩ := hpprod
      refine Or.inr ⟨q, hqS, ?_, ?_⟩
      · rintro rfl
        have h1 : q ∣ 1 := by
          simpa using Nat.dvd_sub hq_dvd (dvd_refl q)
        have hle := Nat.le_of_dvd Nat.one_pos h1
        have h2 := hprime.two_le
        omega
      · have hmul : p ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
          rwa [Nat.ordProj_mul_ordCompl_eq_self]
        rcases hprime.dvd_mul.mp hmul with hp_pow | hp_ord
        · have hp_dvd_2 : p ∣ 2 := hprime.dvd_of_dvd_pow hp_pow
          have hle := Nat.le_of_dvd (by norm_num) hp_dvd_2
          have h2 := hprime.two_le
          exact absurd (by omega) (hp_ne_two p hpS)
        · exact hp_ord
