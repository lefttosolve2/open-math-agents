import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3
-- Credit: @azmiozgen
-- Proof: the factor 1 + 2^a of the product divides 2n = 2^(a+1) m and is odd, so it divides m.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3.H3 := by
  intro n h1 hprod
  have h2mem : 2 ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 (by omega)
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := hprod ▸ Finset.dvd_prod_of_mem _ h2mem
  have hn : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd2 : 1 + 2 ^ n.factorization 2 ∣ 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ, mul_comm (2 ^ n.factorization 2) 2, mul_assoc, hn]; exact hdvd
  have hc : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    have h2 : 2 ^ n.factorization 2 = 2 * 2 ^ (n.factorization 2 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h1]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
  rw [add_comm]
  exact hc.dvd_of_dvd_mul_left hd2
