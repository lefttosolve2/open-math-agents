import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro n hn hv hsq S hS
  rw [← Nat.factorization_def n Nat.prime_two] at hv hsq ⊢
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 (by omega)
  have hodd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hex : ∃ p, p.Prime ∧ p * p ∣ ordCompl[2] n := by
    by_contra h; exact hsq (Nat.squarefree_iff_prime_squarefree.2 fun x hx hd => h ⟨x, hx, hd⟩)
  obtain ⟨p, hp, hpp⟩ := hex
  have hp2 : p ≠ 2 := fun h => hodd ((dvd_mul_right 2 2).trans (h ▸ hpp))
  have hpn : p ^ 2 ∣ n := (pow_two p).symm ▸ hpp.trans (Nat.ordCompl_dvd n 2)
  have hpmem : p ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.2 ⟨hp2, Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans hpn, hn0⟩⟩
  have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := Nat.prod_factorization_pow_eq_self hn0
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  refine ⟨⟨p, (hS p).2 ⟨hp, hp2, hpn⟩⟩, ?_, Nat.div_eq_of_eq_mul_right (by positivity) hself.symm⟩
  by_contra hcard
  have hsingle : n.primeFactors.erase 2 = {p} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hpmem) (by simp; omega)).symm
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem, hsingle, Finset.prod_singleton] at hprod
  rw [hsingle, Finset.prod_singleton] at hself
  have hA : 2 ≤ 2 ^ n.factorization 2 := Nat.le_self_pow (by omega) 2
  have hB : 9 ≤ p ^ n.factorization p := (Nat.pow_le_pow_left (by have := hp.two_le; omega : 3 ≤ p) 2).trans
    (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn0).1 hpn))
  nlinarith only [hprod, hself, hA, hB]
