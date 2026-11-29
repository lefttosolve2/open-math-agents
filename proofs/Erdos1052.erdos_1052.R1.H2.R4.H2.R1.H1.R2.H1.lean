import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.H1 := by
  rintro n q hn hq hres ⟨k, hk⟩
  have hhalf : n.factorization q / 2 = k := by omega
  rw [hhalf] at hres
  have hd : 5 ∣ 1 + q ^ n.factorization q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hk, pow_add, Nat.add_mod, Nat.mul_mod]
    rcases hres with h | h <;> rw [h] <;> decide
  have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  have hp : Nat.Prime 5 := by decide
  have hdn := (hp.dvd_mul.mp (hd.trans hprod)).resolve_left (by decide)
  exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp, hdn, hn.2.ne'⟩⟩, hd⟩
