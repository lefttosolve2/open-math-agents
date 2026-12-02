import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2

/-! Odd prime factors of a local unitary divisor sum `q ^ v_q(n) + 1` divide `n`. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H2 := by
  intro n q p hn hq hp hp2 hdvd
  have hprod := Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hq
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have hdvd' : p ∣ 1 + q ^ n.factorization q := by simpa [add_comm] using hdvd
  have hp2n : p ∣ 2 * n := hdvd'.trans hprod
  have hpn : p ∣ n := by
    rcases hp.dvd_mul.mp hp2n with h2 | h
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
    · exact h
  exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
