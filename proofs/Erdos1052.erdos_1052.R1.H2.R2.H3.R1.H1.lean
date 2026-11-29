import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H1 := by
  intro n hn hnsq
  have hnpos : 0 < n := hn.2
  have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  by_contra hcon
  push_neg at hcon
  apply hnsq
  have hm_dvd_n : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd hdvd2
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd_m : p ∣ n / 2 ^ padicValNat 2 n := dvd_trans (dvd_mul_left p p) hpp
  have hp2_dvd_n : p ^ 2 ∣ n := by
    rw [sq]
    exact dvd_trans hpp hm_dvd_n
  have hp_ne2 : p ≠ 2 := by
    intro hp2eq
    rw [hp2eq] at hp_dvd_m
    have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := Nat.mul_div_cancel' hdvd2
    have hpow_succ : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rcases hp_dvd_m with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := hmul.symm
        _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
        _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring
    have hle : padicValNat 2 n + 1 ≤ padicValNat 2 n := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (padicValNat_dvd_iff_le (Nat.ne_of_gt hnpos)).mp hpow_succ
    omega
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hp_dvd_m hm_dvd_n, Nat.ne_of_gt hnpos⟩
  have hfac_ge2 : 2 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hnpos)).mp hp2_dvd_n
  have hlt := hcon p hp_mem hp_ne2
  omega
