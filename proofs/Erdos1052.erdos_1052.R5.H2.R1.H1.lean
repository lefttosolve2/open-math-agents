import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1.H1 := by
  intro n hn
  have ha := OMA.R_Erdos1052_erdos_1052_R5.one_le_padicValNat_two hn
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).2 ha, hn0⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 1 + n.factorization 2 := by
    have h := congrArg (·.factorization 2) (OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn)
    rw [Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    exact h
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd <| by have := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0); omega
  have hA := Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
  have hs := Finset.sum_le_sum fun p (hp : p ∈ n.primeFactors.erase 2) => show
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤ (1 + p ^ n.factorization p).factorization 2 by
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.1 hp).2
    split_ifs with hc
    · obtain ⟨k, hk⟩ := hc.2
      have h4 : p ^ n.factorization p % 4 = 3 := by
        rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, hc.1]; norm_num
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 (by omega : 2 ^ 2 ∣ 1 + p ^ n.factorization p)
    · obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two (Finset.mem_erase.1 hp).1).pow (n := n.factorization p)
      have := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).1 (show 2 ∣ 1 + p ^ n.factorization p from ⟨k + 1, by omega⟩)
      omega
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at hs
  exact ⟨ha, by omega, by omega⟩
