import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R3.H3: split the odd primes by exponent, count them by the 2-adic valuation of 2 n, and
-- read the unitary divisibility off the product formula, since q ^ e is prime to its own factor 1 + q ^ e.

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

namespace A8U1052

-- sum_udiv_eq_prod and sum_udiv_of_isUnitaryPerfect (the unitary-divisor product formula) are cited from the root reduction
-- Erdos1052.erdos_1052.R1, an imported ancestor of this step.

theorem card_odd_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [Nat.factorization_def n Nat.prime_two]
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const] at h1
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 := h1.trans h2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp h3
  rw [padicValNat.mul (by norm_num) hn0, padicValNat_self] at h4
  omega

theorem prod_dvd_two_part (n : ℕ) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ∣
      (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two]
  · rw [Finset.erase_eq_of_notMem h2]
    exact Dvd.intro_left _ rfl

end A8U1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have hsplit : n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit, Finset.card_union_of_disjoint hdisj]
  · have := A8U1052.card_odd_le hn
    rw [Nat.factorization_def n Nat.prime_two] at this
    exact this
  · intro q hq
    have hqm := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm.1
    set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hP
    set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hQ
    set F := (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) *
      (∏ p ∈ P, (1 + p)) with hF
    have hPe : ∏ p ∈ P, (1 + p) = ∏ p ∈ P, (1 + p ^ n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hodd : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        (∏ p ∈ P, (1 + p ^ n.factorization p)) * ∏ p ∈ Q, (1 + p ^ n.factorization p) := by
      rw [hsplit, Finset.prod_union hdisj]
    have hbig : 2 * n ∣ (1 + q ^ n.factorization q) * F := by
      rw [← hsum]
      refine (A8U1052.prod_dvd_two_part n).trans (dvd_of_eq ?_)
      rw [hodd, hF, hPe, ← Finset.mul_prod_erase _ _ hq]
      ring
    have hqn : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (Dvd.intro_left _ rfl)
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [Nat.coprime_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    exact hcop.dvd_of_dvd_mul_left (hqn.trans hbig)
