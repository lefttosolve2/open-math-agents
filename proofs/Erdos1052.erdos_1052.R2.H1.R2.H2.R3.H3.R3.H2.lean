import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H3.R3
-- Credit: @Atlascassiel

/-! The weight count is pure bookkeeping from the hypotheses. The divisibility uses the unitary
divisor identity `∏ (1 + p ^ e) = 2 * n` from reduction R2 (divisor-sum lemmas by @adammcarter):
the odd part of `∏_{p ∈ S} (1 + p)` divides the odd part of `2 * n`. -/

namespace OMA.Erdos1052UnitaryLedger

open OMA.R_Erdos1052_erdos_1052_R2

lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne', hsum]

lemma odd_part_eq {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ n.factorization 2 *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)) := by
  have hS : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        p ^ n.factorization p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hE1 : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hE2 : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hn' := prod_primeFactors_pow_self hn
  rw [← Finset.mul_prod_erase _ _ h2,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
      (fun p => n.factorization p = 1), hE1, hE2, ← hS] at hn'
  exact hn'.symm.trans (by ring)

end OMA.Erdos1052UnitaryLedger

open OMA.Erdos1052UnitaryLedger in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H2 := by
  intro n hn
  dsimp only
  intro h3 hsum hR1 hS1 hR2
  have hpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hprod := prod_eq_two_mul hn
  have hsplit := odd_part_eq hpos.ne' h2mem
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hRdef
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  constructor
  · have hRsum : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card ≤
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
      rw [Finset.card_filter, Finset.card_eq_sum_ones R, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      by_cases hP : q % 4 = 3 ∧ Odd (n.factorization q)
      · rw [if_pos hP]
        have := hR2 q hq hP.1 hP.2
        omega
      · rw [if_neg hP]
        have := hR1 q hq
        omega
    have hSsum : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Finset.card_eq_sum_ones S]
      exact Finset.sum_le_sum (fun p hp => hS1 p hp)
    omega
  · set M := (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) with hM
    have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have hD1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      exact Nat.ordCompl_dvd _ _
    have hD2 : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub
    have h2n : 2 * n = 2 ^ (n.factorization 2 + 1) * M := by
      conv_lhs => rw [hsplit]
      ring
    have hD : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 ^ (n.factorization 2 + 1) * M := by
      rw [← h2n]
      exact hD1.trans hD2
    have hcop : Nat.Coprime (∏ p ∈ S, ordCompl[2] (1 + p)) (2 ^ (n.factorization 2 + 1)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h
      obtain ⟨p, _, hdvd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hdvd
    exact hcop.dvd_of_dvd_mul_left hD
