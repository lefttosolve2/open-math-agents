import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3.R1.H2.R1.H1: with 5 || n and 3 || n the 3-adic balance forces every prime 2 mod 3 dividing 2^a+1 to be a repeated prime, so the product over T is at most the product over S

namespace OMA.P_Erdos1052_tailbudget

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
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

-- Comparing 3-adic valuations in the product formula; a factor 1 + p ^ e with p = 2 mod 3 and e odd is divisible by 3.
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n ∧
    1 ≤ n.factorization 3 ∧
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 := by
  intro n hn h3
  obtain ⟨ha, -, -⟩ := balance n hn
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have he3 : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 =
      n.factorization 3 := by
    have h : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
        (2 * n).factorization 3 := by rw [hsum]
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add] at h
    exact h
  have hA : (1 + 2 ^ n.factorization 2).factorization 3 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 3) h2mem
  have hA3 : (1 + 3 ^ n.factorization 3).factorization 3 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.add_sum_erase (n.primeFactors.erase 2)
      (fun p => (1 + p ^ n.factorization p).factorization 3) h3mem
  have hz : (1 + 3 ^ n.factorization 3).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
      omega)
  have hpt : ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      (if p % 3 = 2 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 3 := by
    intro p hp
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have h3' : 3 ∣ p + 1 := by omega
      exact (Nat.prime_three.dvd_iff_one_le_factorization hne).mp (h3'.trans h)
    · exact Nat.zero_le _
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.card_filter] at hs
  refine ⟨ha, he3, by omega, by omega⟩

-- With 5 || n and 3 || n the 3-adic balance leaves no room for a second simple prime that is 2 mod 3, so the listed primes are repeated primes.
theorem tail : ∀n : ℕ, ∀S : Finset ℕ, Erdos1052.IsUnitaryPerfect n → 2∣n → 5∣n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) →
    ((∏p∈S,(1+5/(p:ℚ)))≤5001/5000) → ∀ T : Finset ℕ, (∀p∈T,p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^(padicValNat 2 n)+1) →
      (∏p∈T,(1+5/(p:ℚ)))≤5001/5000 := by
  intro n S hn h2 h5 hS hbig hprod T hT
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hsmall : ∀ p, p.Prime → p ≠ 2 → p < 25000 → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hlt hd
    have h1 := (hp.dvd_iff_one_le_factorization hn0).mp hd
    by_contra hne
    have hsq : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    have := hbig p ((hS p).mpr ⟨hp, hp2, hsq⟩)
    omega
  have hf5 : n.factorization 5 = 1 := hsmall 5 (by norm_num) (by norm_num) (by norm_num) h5
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have h6 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h5mem
  rw [hsum] at h6
  have h6' : 1 + 5 ^ n.factorization 5 = 6 := by rw [hf5]; norm_num
  rw [h6'] at h6
  have h3 : 3 ∣ n := by omega
  have hf3 : n.factorization 3 = 1 := hsmall 3 Nat.prime_three (by norm_num) (by norm_num) h3
  obtain ⟨-, -, -, hcard⟩ := step n hn h3
  rw [hf3] at hcard
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hsub : T ⊆ S := by
    intro p hp
    obtain ⟨hpr, hm, hgt, hd⟩ := hT p hp
    have hp2 : p ≠ 2 := by omega
    have hdn : p ∣ n := by
      have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
      rw [hsum, Nat.factorization_def n Nat.prime_two, add_comm] at h
      exact (hpr.dvd_mul.mp (hd.trans h)).resolve_left (fun h' =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h'))
    rw [hS]
    refine ⟨hpr, hp2, ?_⟩
    by_contra hsq
    have h1 := (hpr.dvd_iff_one_le_factorization hn0).mp hdn
    have hlt : n.factorization p < 2 := by
      by_contra hge
      exact hsq ((hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    have hfp : n.factorization p = 1 := by omega
    have h5p : (5 : ℕ) ≠ p := by omega
    have hsub2 : ({5, p} : Finset ℕ) ⊆ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p)) := by
      intro q hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
      rcases hq with hq | hq
      · rw [hq]
        exact ⟨⟨by norm_num, by norm_num, h5mem⟩, by norm_num, by rw [hf5]; exact odd_one⟩
      · rw [hq]
        exact ⟨⟨by omega, hp2, Nat.mem_primeFactors.mpr ⟨hpr, hdn, hn0⟩⟩, hm, by rw [hfp]; exact odd_one⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair h5p] at hc
    omega
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_) hprod
  · intro p _
    positivity
  · intro p _ _
    have h : (0 : ℚ) ≤ 5 / (p : ℚ) := by positivity
    linarith

end OMA.P_Erdos1052_tailbudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_tailbudget.tail
