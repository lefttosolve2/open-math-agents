import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2

/-! A prime congruent to three modulo four divides a component of odd exponent. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2.H1 := by
  intro n hn p hp hfour
  have hprime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨q, hq, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  refine ⟨q, hq, ?_, hdiv⟩
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, hk, pow_add] at hz
  have hs : ((q : ZMod p) ^ k) ^ 2 = -1 := by
    rw [sq]
    linear_combination hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by omega)
