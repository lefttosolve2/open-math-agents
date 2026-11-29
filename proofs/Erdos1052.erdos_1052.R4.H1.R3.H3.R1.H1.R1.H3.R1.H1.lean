import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1.H1 := by
  intro n hn q hq he hp
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hpos := hprime.pos
  have hmem : 2 * q - 1 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hp]
    decide
  have hbalance := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  rw [← Finset.mul_prod_erase _ _ hmem, hp, pow_one,
    show 1 + (2 * q - 1) = 2 * q by omega, Nat.mul_assoc] at hbalance
  have hcancel := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hbalance
  obtain ⟨k, hk⟩ := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr he
  rw [pow_two, Nat.mul_assoc] at hk
  have hd := Nat.eq_of_mul_eq_mul_left hpos (hcancel.trans hk)
  obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp (Dvd.intro k hd.symm)
  exact ⟨r, (Finset.mem_erase.mp hr).2, (Finset.mem_erase.mp hr).1, by
    simpa only [Nat.add_comm 1] using hdr⟩
