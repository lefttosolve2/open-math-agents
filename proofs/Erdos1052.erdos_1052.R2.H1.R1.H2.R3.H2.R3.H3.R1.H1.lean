import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R3.H3.R1.H1: each simple odd prime p with q dividing p + 1 contributes a factor q to the product formula, whose value is 2 n

-- sum_udiv_eq_prod and sum_udiv_of_isUnitaryPerfect (the unitary-divisor product formula) are cited from the root reduction
-- Erdos1052.erdos_1052.R2, an imported ancestor of this step.

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

-- Each simple odd prime p with q dividing p + 1 contributes a factor q to the product formula, whose value is 2 n.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro n q hn hq S R c hqc
  have hqc' : q ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p := hqc
  show ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
    (fun p => q ∣ p + 1)).card ≤ n.factorization q
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hq2 : q ≠ 2 := by
    intro h
    obtain ⟨p, hpR, hqp⟩ := (hq.prime.dvd_finset_prod_iff _).mp hqc'
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpR).1
    have hqe := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
    apply (Finset.mem_filter.mp hpR).2.1
    rw [← hqe]
    exact h
  have h1 : ∏ _p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => q ∣ p + 1), q ∣
      ∏ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
        (fun p => q ∣ p + 1), (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    rw [hp2.2.2, pow_one, add_comm]
    exact hp1.2
  rw [Finset.prod_const] at h1
  have h2 : ∏ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => q ∣ p + 1), (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have h3 := h1.trans h2
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have h4 := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp h3
  have hz : padicValNat q 2 = 0 := padicValNat.eq_zero_of_not_dvd
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  rw [padicValNat.mul (by norm_num) hn0, hz, zero_add] at h4
  rw [Nat.factorization_def n hq]
  exact h4
