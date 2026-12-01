import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1.H1 := by
  intro n hn S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have sub : S ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.2, hn0⟩
  have hd : (∏ _p ∈ S, 2) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨pr, hodd, _⟩ := hS p hp
    exact even_iff_two_dvd.mp (odd_one.add_odd (pr.odd_of_ne_two hodd).pow)
  have hfull := hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  rw [Finset.prod_const, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hfull
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero hn0)).mp hfull
  rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at bound
  omega
