import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H1.R1.H1: 2-adic balance split over the simple and the repeated odd primes; a repeated odd prime exists when the odd part is not squarefree

namespace OMA.P_Erdos1052_conserve

-- sum_udiv_of_isUnitaryPerfect and the product formula sum_udiv_eq_prod come from the imported
-- ancestor reduction Erdos1052.erdos_1052.R1 (its author's proof).
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

-- A unitary perfect number is even: otherwise every factor 1 + p ^ e is even, so there is one prime and 1 + p ^ e = 2 p ^ e.
theorem two_dvd (n : ℕ) (hn0 : n ≠ 0)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) : 2 ∣ n := by
  by_contra hodd
  have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h
    exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (hne2 p hp)).pow
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const, hsum] at h1
  have hk1 : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
    have h3 := h2.trans h1
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h3
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
  · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h2, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hsum hpp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    have h2 := hpr.two_le
    omega

-- If c (t + 1) <= d t for each variable then the product of the c's times the product of the (t + 1) is at most the product of the d's times the product of the t's.
-- Two prime powers: only 2 * 3.
-- Three prime powers: only 4 * 3 * 5 and 2 * 9 * 5.
-- Four prime powers 2^a, 3^b, X, Y: impossible.
-- A unitary perfect multiple of 3 with at most four prime factors is 6, 60 or 90.
-- A unitary perfect number prime to 3 has 2^a >= 4 and every odd prime power >= 7, which is too small for at most four prime factors.
-- A unitary perfect number with at most four prime factors is 6, 60 or 90.
-- Comparing 2-adic valuations in the product formula; a factor 1 + p ^ e with p = 3 mod 4 and e odd is divisible by 4.
theorem balance : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2d := two_dvd n hn0 hsum hpp
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      1 + n.factorization 2 := by
    have h : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        (2 * n).factorization 2 := by rw [hsum]
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h
    exact h
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega)
  have hA : (1 + 2 ^ n.factorization 2).factorization 2 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
  have hpt : ∀ p ∈ n.primeFactors.erase 2,
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have h3 : 4 ∣ p + 1 := by omega
      have h4 : 4 ∣ 1 + p ^ n.factorization p := h3.trans h
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [← h22] at h4
      have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
      omega
    · obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) :=
        (hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
      have h2 : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
      have h5 := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp h2
      omega
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at hs
  refine ⟨ha, by omega, by omega⟩
-- The 2-adic balance split over the simple odd primes P and the repeated odd primes Q; Q is not empty when the odd part is not squarefree.
theorem conserve : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (¬ (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧ (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2) := by
  intro n hn hsq _ P Q
  have hPm : ∀ x, x ∈ P ↔ x ∈ n.primeFactors ∧ (x ≠ 2 ∧ n.factorization x = 1) :=
    fun x => Finset.mem_filter
  have hQm : ∀ x, x ∈ Q ↔ x ∈ n.primeFactors ∧ (x ≠ 2 ∧ n.factorization x ≠ 1) :=
    fun x => Finset.mem_filter
  obtain ⟨-, hbal, -⟩ := balance n hn
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hE : n.primeFactors.erase 2 = P ∪ Q := by
    ext x
    rw [Finset.mem_erase, Finset.mem_union, hPm, hQm]
    constructor
    · rintro ⟨h2, hx⟩
      by_cases h1 : n.factorization x = 1
      · exact Or.inl ⟨hx, h2, h1⟩
      · exact Or.inr ⟨hx, h2, h1⟩
    · rintro (h | h)
      · exact ⟨h.2.1, h.1⟩
      · exact ⟨h.2.1, h.1⟩
  have hdisj : Disjoint P Q :=
    Finset.disjoint_left.mpr (fun x hs hr => ((hQm x).mp hr).2.2 ((hPm x).mp hs).2.2)
  rw [hE, Finset.sum_union hdisj] at hbal
  have hP1 : ∑ x ∈ P, (1 + x ^ n.factorization x).factorization 2 =
      ∑ p ∈ P, (p + 1).factorization 2 :=
    Finset.sum_congr rfl (fun x hx => by rw [((hPm x).mp hx).2.2, pow_one, add_comm])
  rw [hP1] at hbal
  have hQ2 : ∀ q ∈ Q, 2 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hqm, -, hq1⟩ := (hQm q).mp hq
    have := ((Nat.prime_of_mem_primeFactors hqm).dvd_iff_one_le_factorization hn0).mp
      (Nat.dvd_of_mem_primeFactors hqm)
    omega
  refine ⟨hbal.symm, ?_, hQ2, ?_⟩
  · rw [← Nat.factorization_def n Nat.prime_two] at hsq
    have hm0 : n / 2 ^ n.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hn0).ne'
    rw [Nat.squarefree_iff_factorization_le_one hm0] at hsq
    push_neg at hsq
    obtain ⟨p, hp⟩ := hsq
    rw [Nat.factorization_ordCompl, Finsupp.erase_apply] at hp
    split_ifs at hp with h2
    · omega
    · apply Finset.card_pos.mpr
      refine ⟨p, (hQm p).mpr ⟨?_, h2, by omega⟩⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
  · intro q hq
    obtain ⟨hqm, hq2, -⟩ := (hQm q).mp hq
    have hpr := Nat.prime_of_mem_primeFactors hqm
    obtain ⟨k, hk⟩ : Odd (q ^ n.factorization q) := (hpr.odd_of_ne_two hq2).pow
    have h2 : 2 ∣ 1 + q ^ n.factorization q := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2

end OMA.P_Erdos1052_conserve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H1_R1.H1 :=
  OMA.P_Erdos1052_conserve.conserve
