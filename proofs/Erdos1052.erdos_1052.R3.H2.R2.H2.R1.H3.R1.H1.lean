import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1
-- Credit: @dogaozden
-- Uses the unitary product formula ucnt1052_formula from the merged ancestor reduction R3.H2.R2.

theorem OMA.opusE_two_pow_mod_four (e : ℕ) : 2 ^ e % 4 ≠ 3 := by
  cases e with
  | zero => simp
  | succ k =>
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1 := by
  intro n hn
  have hpos := hn.2
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  set O := n.primeFactors.filter (fun p => p ≠ 2) with hO
  set Q := n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3) with hQ
  have hQO : Q ⊆ O := by
    intro p hp
    rw [hQ, Finset.mem_filter] at hp
    rw [hO, Finset.mem_filter]
    refine ⟨hp.1, ?_⟩
    rintro rfl
    exact OMA.opusE_two_pow_mod_four _ hp.2
  have hsum : O.card + Q.card = ∑ p ∈ O, (if p ∈ Q then 2 else 1) := by
    have hc := Finset.card_filter_add_card_filter_not (s := O) (fun p => p ∈ Q)
    have hf : O.filter (fun p => p ∈ Q) = Q := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQO]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hf]
    rw [hf] at hc
    omega
  have hd2 : 2 ^ (O.card + Q.card) ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [hsum, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    split_ifs with hq
    · have h3 := (Finset.mem_filter.1 hq).2
      rw [show (2:ℕ) ^ 2 = 4 by norm_num]
      apply Nat.dvd_of_mod_eq_zero
      omega
    · rw [hO, Finset.mem_filter] at hp
      have hpp := (Nat.mem_primeFactors.1 hp.1).1
      have hodd : Odd p := hpp.odd_of_ne_two hp.2
      have hodd' : Odd (p ^ n.factorization p) := hodd.pow
      rw [pow_one]
      exact even_iff_two_dvd.mp (by rw [add_comm]; exact hodd'.add_one)
  have hd1 : ∏ p ∈ O, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hform]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hd3 : 2 ^ (O.card + Q.card) ∣ 2 * n := dvd_trans hd2 hd1
  have hv : O.card + Q.card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).mp hd3
  have hv2 : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    ring
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  omega
