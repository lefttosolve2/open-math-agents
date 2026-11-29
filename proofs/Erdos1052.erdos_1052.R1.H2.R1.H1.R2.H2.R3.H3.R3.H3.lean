import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3.H3
-- Structural facts on the odd prime factors of a unitary perfect number, from the product
-- identity prod (1 + p^e) = 2 n (merged lemmas of reduction Erdos1052.erdos_1052.R1).

namespace OMA.E1052StructR3H3

theorem prod_id {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem erase_split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
  tauto

theorem split_disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2

theorem two_pow_card_dvd (n : ℕ) :
    2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
  have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
  exact (odd_one.add_odd hodd.pow).two_dvd

theorem full_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
      = 2 * n := by
  rw [← prod_id hn]
  exact Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2

theorem card_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    refine (two_pow_card_dvd n).trans ?_
    rw [← prod_id hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hn0)).mpr hd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega

theorem main (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    (n.primeFactors.erase 2).card =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ∧
    (∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) *
        (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
          (1 + r ^ n.factorization r)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hQne : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hsq
    rw [← hf]
    have hpos : n / 2 ^ n.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hn0).ne'
    rw [Nat.squarefree_iff_factorization_le_one hpos]
    intro p
    rw [Nat.factorization_ordCompl]
    by_cases hp2 : p = 2
    · subst hp2
      simp
    · rw [Finsupp.erase_ne hp2]
      by_cases h1 : n.factorization p = 1
      · omega
      · by_cases hpm : p ∈ n.primeFactors
        · have : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
            Finset.mem_filter.mpr ⟨hpm, hp2, h1⟩
          rw [hE] at this
          exact absurd this (Finset.notMem_empty p)
        · have h0 : n.factorization p = 0 := by
            by_contra h0
            exact hpm (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0)
          omega
  refine ⟨?_, ?_, Finset.card_pos.mpr hQne, ?_⟩
  · rw [erase_split n, Finset.card_union_of_disjoint (split_disj n)]
  · rw [← hf]
    exact card_le hn
  · intro q hq
    obtain ⟨hqm, hq2, hq1⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have h2mem : 2 ∈ n.primeFactors := by
      by_contra h2
      have hc := card_le hn
      have h0 : n.factorization 2 = 0 := by
        by_contra h0
        exact h2 (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0)
      rw [Finset.erase_eq_of_notMem h2] at hc
      -- n has at most one prime factor, all odd: n = q^e and 1 + q^e = 2 q^e forces q^e = 1
      have hsub : n.primeFactors = {q} := by
        refine (Finset.eq_singleton_iff_unique_mem.mpr ⟨hqm, fun x hx => ?_⟩)
        have h1 : n.primeFactors.card ≤ 1 := by omega
        exact Finset.card_le_one.mp h1 x hx q hqm
      have hp := prod_id hn
      have hs := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
      rw [hsub, Finset.prod_singleton] at hp hs
      rw [hs] at hp
      have hn1 : n = 1 := by omega
      rw [hn1] at hqm
      simp at hqm
    have hfull := full_split hn h2mem
    rw [erase_split n, Finset.prod_union (split_disj n),
      ← Finset.mul_prod_erase _ _ hq, hf] at hfull
    have hP : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP] at hfull
    have hdvd : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) *
        (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
          (1 + r ^ n.factorization r)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
      have h1 : q ^ n.factorization q ∣ 2 * n :=
        (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
      rw [← hfull] at h1
      convert h1 using 1
      ring
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      simp
    exact hcop.dvd_of_dvd_mul_left hdvd

end OMA.E1052StructR3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3.H3 := by
  intro n hn hsq
  exact OMA.E1052StructR3H3.main n hn hsq
