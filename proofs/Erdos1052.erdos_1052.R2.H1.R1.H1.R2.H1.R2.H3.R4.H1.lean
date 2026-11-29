import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4
import Mathlib

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4.H1 := by
  intro n hn hS
  dsimp only
  have ha5 : 5 ≤ n.factorization 2 := by
    by_contra hlt
    have hcases := small_two_exponent hn (by omega)
    have hsub : n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) ⊆ ({3, 5} : Finset ℕ) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primeFactors hq'.1
      have hqd := Nat.dvd_of_mem_primeFactors hq'.1
      have hq2 := hq'.2.1
      have hdiv : q ∣ 2 * (2 * (3 * (3 * 5))) := by
        rcases hcases with rfl | rfl | rfl
        · exact dvd_trans hqd (by decide : 6 ∣ 2 * (2 * (3 * (3 * 5))))
        · exact dvd_trans hqd (by decide : 60 ∣ 2 * (2 * (3 * (3 * 5))))
        · exact dvd_trans hqd (by decide : 90 ∣ 2 * (2 * (3 * (3 * 5))))
      rcases hqp.dvd_mul.mp hdiv with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
      · rcases hqp.dvd_mul.mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h) hq2
        · rcases hqp.dvd_mul.mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h]; simp
          · rcases hqp.dvd_mul.mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h]; simp
            · rw [(Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp h]; simp
    have hcard : (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide : ({3, 5} : Finset ℕ).card ≤ 2)
    omega
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2m
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hseed2n
  have hcop_seed : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact ⟨2 ^ (n.factorization 2 - 1), by
      have : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ']⟩
  have hseed_odd : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 :=
    hcop_seed.dvd_of_dvd_mul_left hseed2n
  have hFdvd : 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∣ n / 2 ^ n.factorization 2 :=
    dvd_trans (fermat_dvd_seed (by omega)) hseed_odd
  have hcnt := odd_prime_count_le_v2_succ hn
  have hpart : n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpm⟩; by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpm, hp2, h1⟩
      · exact Or.inr ⟨hpm, hp2, h1⟩
    · rintro (⟨hpm, hp2, _⟩ | ⟨hpm, hp2, _⟩) <;> exact ⟨hp2, hpm⟩
  have hdisj : Disjoint
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2.2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  exact ⟨ha5, hFdvd, hcnt⟩
