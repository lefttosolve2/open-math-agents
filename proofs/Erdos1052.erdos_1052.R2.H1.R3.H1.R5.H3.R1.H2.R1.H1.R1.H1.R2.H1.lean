import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro p a hp hodd ⟨q, hq, hlarge⟩
  have hqa := Nat.le_of_mem_primeFactors hq
  have hn : 1 < 2 * a := by omega
  have hbase : 2 ≤ p - 1 := by have := hp.two_le; omega
  refine lt_of_le_of_lt ?_ (Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne_one)
  apply Finset.sup_le
  intro r hr
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.totient_prime hprime] at hd
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < 2 * a)) hd
  calc
    id r ≤ 2 ^ (r - 1) := by
      have := (r - 1).lt_two_pow_self
      simp only [id_eq]
      omega
    _ ≤ 2 ^ (2 * a).totient := Nat.pow_le_pow_right (by decide) he
    _ ≤ (p - 1) ^ (2 * a).totient := Nat.pow_le_pow_left hbase _
