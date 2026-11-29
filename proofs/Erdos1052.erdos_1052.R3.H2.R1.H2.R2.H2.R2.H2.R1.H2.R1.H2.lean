import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro n hpos ha hprod
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hval]
    omega
  have hfac_dvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hprod, add_comm, ← hval]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hfac_dvd' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have heq : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ', mul_assoc, hmul]
    rw [heq]
    exact hfac_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ?_
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 := (Nat.dvd_add_right h2p).mp h
    omega
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n :=
    hcop.dvd_of_dvd_mul_left hfac_dvd'
  have hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    have hfac := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hval] at hfac
    rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
    have h2zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      have := (Nat.dvd_add_left h2p).mp h
      omega
    rw [h2zero, zero_add] at hfac
    omega
  exact ⟨hdvd, hsum⟩
