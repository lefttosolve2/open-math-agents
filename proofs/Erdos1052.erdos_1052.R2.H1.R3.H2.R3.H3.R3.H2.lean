import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R3.H2 := by
  classical
  intro n hn
  dsimp only
  intro _ha3 hsumRP hgeR hgeP hR3
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  refine ⟨?_, ?_⟩
  · let p4 (q : ℕ) : Prop := q % 4 = 3 ∧ Odd (n.factorization q)
    have hptR : ∀ q ∈ R, (if p4 q then 1 else 0) + 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
      intro q hq
      by_cases h : p4 q
      · have h2 := hR3 q hq h.1 h.2
        simp only [if_pos h]
        omega
      · have h1 := hgeR q hq
        simp only [if_neg h]
        omega
    have hsumR_le : (R.filter p4).card + R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
      have hs := Finset.sum_le_sum hptR
      rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one] at hs
      exact hs
    have hsumP_le : P.card ≤ ∑ p ∈ P, (1 + p).factorization 2 := by
      calc
        P.card = ∑ _p ∈ P, 1 := by simp
        _ ≤ ∑ p ∈ P, (1 + p).factorization 2 := Finset.sum_le_sum hgeP
    change n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) at hsumRP
    change (R.filter p4).card + R.card + P.card ≤ n.factorization 2 + 1
    omega
  · obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hdisj : Disjoint R P := Finset.disjoint_left.mpr fun p hr hp =>
      (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hp).2.2
    have hunion : R ∪ P = n.primeFactors.erase 2 := by
      ext p
      simp only [R, P, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      by_cases h : n.factorization p = 1 <;> tauto
    have hP_pow : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by simp only [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hn_eq : n = 2 ^ n.factorization 2 * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ P, p)) := by
      have e1 := (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
      rw [hself, ← hunion, Finset.prod_union hdisj, hP_pow] at e1
      exact e1
    have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) *
        ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ P, p)) := by
      conv_lhs => rw [hn_eq]
      rw [pow_succ]
      ring
    have hP_shift : ∏ p ∈ P, (1 + p) = ∏ p ∈ P, (1 + p ^ n.factorization p) :=
      Finset.prod_congr rfl fun p hp => by simp only [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hdvd_P : (∏ p ∈ P, ordCompl[2] (1 + p)) ∣ ∏ p ∈ P, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2
    have hdvd_2n : (∏ p ∈ P, ordCompl[2] (1 + p)) ∣ 2 * n := by
      refine hdvd_P.trans ?_
      rw [hP_shift, ← hsum]
      exact Finset.prod_dvd_prod_of_subset P n.primeFactors
        (fun p => 1 + p ^ n.factorization p) (Finset.filter_subset _ _)
    rw [h2n_eq] at hdvd_2n
    have hcop : (∏ p ∈ P, ordCompl[2] (1 + p)).Coprime (2 ^ (n.factorization 2 + 1)) := by
      refine (Nat.coprime_prod_left_iff.mpr fun p _ => ?_).pow_right _
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).symm
    exact hcop.dvd_of_dvd_mul_left hdvd_2n
