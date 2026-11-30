import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H3.R3
-- Credit: @brunopjacob

/-! Write `a` for the exponent of 2 in `n`. Since `a ≥ 1`, the prime 2 is a prime factor of `n`,
so its factor `1 + 2 ^ a` divides the product, which is `2 * n = 2 ^ (a + 1) * (n / 2 ^ a)`.
Being odd, `1 + 2 ^ a` is coprime to `2 ^ (a + 1)` and therefore divides `n / 2 ^ a`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H3 := by
  intro n ha hprod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hn : 2 * n = n / 2 ^ n.factorization 2 * 2 ^ (n.factorization 2 + 1) := by
    have h := Nat.div_mul_cancel (Nat.ordProj_dvd n 2)
    rw [pow_succ]
    calc 2 * n = 2 * (n / 2 ^ n.factorization 2 * 2 ^ n.factorization 2) := by rw [h]
      _ = n / 2 ^ n.factorization 2 * (2 ^ n.factorization 2 * 2) := by ring
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2 : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
  rw [hn] at hdvd
  have := hcop.dvd_of_dvd_mul_right hdvd
  rwa [add_comm] at this
