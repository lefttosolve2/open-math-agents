import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3

/-! Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R3.H3: simple odd-prime non-collision obstruction. -/

namespace UnitaryCore
theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn

theorem up_prod_and_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ 1 ≤ padicValNat 2 n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2dvd : 2 ∣ n := by
    by_contra hnot2
    have hodd_p : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpne2 : p ≠ 2 := fun h => hnot2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      rw [add_comm, ← even_iff_two_dvd]
      exact (hpr.odd_of_ne_two hpne2).pow.add_one
    by_cases hcard : 2 ≤ n.primeFactors.card
    · have hdvd2 : 2 ^ n.primeFactors.card ∣ 2 * n := by
        rw [← hsum, ← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ hodd_p
      have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans hdvd2
      omega
    · by_cases h0 : n.primeFactors.card = 0
      · have hemp := Finset.card_eq_zero.mp h0
        have hself := prod_primeFactors_pow_self hpos.ne'
        rw [hemp, Finset.prod_empty] at hself
        have hn1 : n = 1 := hself.symm
        subst hn1
        norm_num at hsum
      · have h1 : n.primeFactors.card = 1 := by omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
        have hp2 := (Nat.prime_of_mem_primeFactors hp_mem).two_le
        have hple := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hp_mem)
        have hself := prod_primeFactors_pow_self hpos.ne'
        rw [hp, Finset.prod_singleton] at hsum hself
        omega
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [← hval]
    exact Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvd
  exact ⟨hpos, ha_pos, hsum⟩
end UnitaryCore


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3.H3 := by
  intro n r hn hr hr2 hle b hb c hc hbc hrb hrc
  obtain ⟨hpos, _, hprod⟩ := UnitaryCore.up_prod_and_even hn
  have hsub : ({b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hmul_dvd : (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) ∣ 2 * n := by
    rw [← hprod]
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hbc] at h
  have hr2_dvd : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hrb hrc).trans hmul_dvd
  have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) (by omega : 2 * n ≠ 0)).mpr hr2_dvd r
  rw [hr.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)),
    zero_add] at hfac
  omega
