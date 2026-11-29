import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H1 := by
  intro n h
  have hpos : 0 < n := h.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have heven : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ heven).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega
