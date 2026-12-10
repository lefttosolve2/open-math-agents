import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1.H3 := by
  classical
  intro d e c B S hS hdiv hcut h8
  by_cases hc : c = 0
  · simp [hc]
  have hd : d ≠ 0 := by
    rintro rfl
    exact h8 (dvd_zero 8)
  have hB := (Nat.factorial_pos B).ne'
  have hfourc : 4 * c ≠ 0 := Nat.mul_ne_zero (by decide) hc
  have hpow : 2 ^ e ≠ 0 := pow_ne_zero _ (by decide)
  have hS0 : ∀ r ∈ S, r ≠ 0 := fun r hr => (hS r hr).ne_zero
  have hP0 : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
  have hsrc := (Nat.factorization_le_iff_dvd hd
    (Nat.mul_ne_zero (Nat.mul_ne_zero hpow hc) hP0)).mpr hdiv
  apply (Nat.factorization_le_iff_dvd hd (Nat.mul_ne_zero hfourc hB)).mp
  intro p
  rw [Nat.factorization_mul hfourc hB, Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hc]
  simp only [Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      have hl : d.factorization 2 < 3 := by
        by_contra! h
        exact h8 ((Nat.prime_two.pow_dvd_iff_le_factorization hd).mpr h)
      have hf : (4 : ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n := 2) Nat.prime_two
      omega
    · by_cases hdv : p ∣ d
      · have hb := hsrc p
        rw [Nat.factorization_mul (Nat.mul_ne_zero hpow hc) hP0,
          Nat.factorization_mul hpow hc] at hb
        simp only [Finsupp.add_apply] at hb
        have he : (2 ^ e).factorization p = 0 := by
          simp [Nat.prime_two.factorization_pow, hp2]
        have hs : (∏ r ∈ S, r).factorization p = if p ∈ S then 1 else 0 := by
          rw [Nat.factorization_prod_apply hS0]
          calc
            _ = ∑ r ∈ S, if r = p then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro r hr
              rw [(hS r hr).factorization, Finsupp.single_apply]
            _ = _ := by simp
        rw [he, hs] at hb
        by_cases hm : p ∈ S
        · have hf := hp.factorization_pos_of_dvd hB (hp.dvd_factorial.mpr (hcut p hm hdv))
          simp only [hm, if_true] at hb
          omega
        · simp only [hm, if_false] at hb
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hdv]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

