import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H1.R2.H2: from the unitary product identity
-- prod (1 + p^e) = 2 n, the 2-adic valuation of the odd components sums to v2(n) + 1, and for every
-- odd prime l the components with l | 1 + p^e number at most v_l(n).

namespace OMA.P_Erdos1052_usig_valuations

theorem fact_two_mul_odd (n l : ℕ) (hn : n ≠ 0) (hl : l ≠ 2) :
    (2 * n).factorization l = n.factorization l := by
  rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply, if_neg (Ne.symm hl), zero_add]

theorem fact_two_mul_two (n : ℕ) (hn : n ≠ 0) :
    (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_same, add_comm]

theorem fact_prod (n l : ℕ) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization l =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization l := by
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]

theorem dvd_of_mod_eq_pred (x l : ℕ) (hl : 2 ≤ l) (h : x % l = l - 1) : l ∣ 1 + x := by
  have hd := Nat.div_add_mod x l
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [h, Nat.add_sub_cancel] at hd
  refine ⟨x / (m + 1) + 1, ?_⟩
  linarith

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H2 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  constructor
  · have h1 := fact_prod n 2
    rw [hprod, fact_two_mul_two n hn0] at h1
    rw [h1]
    by_cases h2 : 2 ∈ n.primeFactors
    · apply Finset.sum_erase
      have hpos : 0 < n.factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2)
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hk, pow_succ] at hdvd
      have h21 : 2 ∣ 1 := (Nat.dvd_add_left (dvd_mul_left 2 (2 ^ k))).mp hdvd
      omega
    · rw [Finset.erase_eq_of_notMem h2]
  · intro l hl hl2
    have h1 := fact_prod n l
    rw [hprod, fact_two_mul_odd n l hn0 hl2] at h1
    rw [h1]
    calc (n.primeFactors.filter (fun p => p ^ n.factorization p % l = l - 1)).card
        = ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % l = l - 1), 1 := by
          rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % l = l - 1),
            (1 + p ^ n.factorization p).factorization l := by
          apply Finset.sum_le_sum
          intro p hp
          have hm := (Finset.mem_filter.mp hp).2
          exact Nat.Prime.factorization_pos_of_dvd hl (by omega)
            (dvd_of_mod_eq_pred _ l hl.two_le hm)
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)

end OMA.P_Erdos1052_usig_valuations

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H2 :=
  OMA.P_Erdos1052_usig_valuations.step
