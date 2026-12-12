import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
open Finset

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1
-- Credit: @futurum-dev

/-! The exponent of p in n (n-1) ... (n-8) is the sum of the exponents of the factors. Since p > 17 at most one
factor n - i is divisible by p. If none is, the exponent is 0. Otherwise p divides the descending factorial, so
p^2 <= 2 (n mod p^2): this is a Kummer carry at position 2, so p divides C(2n, n); and p^2 does not divide n - i,
because then n mod p^2 = i <= 8. So the exponent on the left is at most 1. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n p hn hp hp17 _ hcarry
  have := Fact.mk hp
  show (n.descFactorial (8 + 1)).factorization p ≤ n.centralBinom.factorization p
  have key1 : (n.descFactorial (8 + 1)).factorization p
      = ∑ i ∈ range (8 + 1), padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
    exact sum_congr rfl fun i _ => Nat.factorization_def _ hp
  have key2 := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1) hp
    (by have := Nat.log_le_self p (n + n); omega)
  have hset : (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)
      = (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    ext j
    simp only [mem_filter, two_mul]
  rw [key1, Nat.centralBinom_eq_two_mul_choose, two_mul, key2, hset]
  by_cases hex : ∃ i0, i0 ≤ 8 ∧ p ∣ n - i0
  · obtain ⟨i0, hi0, hdvd⟩ := hex
    have hsingle : ∑ i ∈ range (8 + 1), padicValNat p (n - i)
        = padicValNat p (n - i0) := by
      apply sum_eq_single i0
      · intro j hj hne'
        have hj' := mem_range.mp hj
        apply padicValNat.eq_zero_of_not_dvd
        intro hdj
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · have h1 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hdvd
          have h2 : (n - j) - (n - i0) = i0 - j := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
        · have h1 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hdvd hdj
          have h2 : (n - i0) - (n - j) = j - i0 := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
      · intro hnot
        exact absurd (mem_range.mpr (by omega)) hnot
    rw [hsingle]
    have hdesc : p ∣ n.descFactorial 9 := by
      rw [Nat.descFactorial_eq_prod_range]
      exact hdvd.trans (dvd_prod_of_mem (fun i => n - i) (mem_range.mpr (by omega)))
    have hc := hcarry hdesc
    have hp2 : 17 * 17 < p ^ 2 := by nlinarith
    have hcard : 1 ≤ ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_Ico.mpr ⟨by norm_num, by omega⟩, hc⟩⟩
    refine le_trans ?_ hcard
    by_contra hgt
    rw [not_le] at hgt
    have hd2 : p ^ 2 ∣ n - i0 := (padicValNat_dvd_iff_le (by omega)).mpr hgt
    obtain ⟨m, hm⟩ := hd2
    have hmod : n % p ^ 2 = i0 := by
      rw [show n = i0 + p ^ 2 * m by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hc
    omega
  · have hzero : ∑ i ∈ range (8 + 1), padicValNat p (n - i) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := mem_range.mp hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      exact hex ⟨j, by omega, hdj⟩
    rw [hzero]
    exact Nat.zero_le _
