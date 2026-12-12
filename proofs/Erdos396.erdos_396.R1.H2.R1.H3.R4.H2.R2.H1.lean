import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2
import Mathlib

-- Kummer: the valuation of the central binomial coefficient is the carry count in the hypothesis.
-- Among L < p consecutive integers at most one is divisible by p, so the falling factorial has
-- the valuation of that single factor.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2.H1 := by
  intro L n p hLn hp hLp h
  have : Fact p.Prime := ⟨hp⟩
  have hcb : n.centralBinom.factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
      padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    have e : 2 * n - n = n := by omega
    rw [e, two_mul (n % p ^ j)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, Nat.lt_succ_iff.mp h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, Nat.lt_succ_of_le h2⟩, h3⟩
  rw [hcb, Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    have := Finset.mem_range.mp hi
    omega), Finsupp.finsetSum_apply]
  by_cases hex : ∃ i ∈ Finset.range L, p ∣ n - i
  · obtain ⟨i0, hi0, hdvd⟩ := hex
    have hi0L := Finset.mem_range.mp hi0
    have hz : ∀ j ∈ Finset.range L, j ≠ i0 → (n - j).factorization p = 0 := by
      intro j hj hne
      have hjL := Finset.mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hj_dvd
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hj_dvd hdvd
        have e : (n - j) - (n - i0) = i0 - j := by omega
        rw [e] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hdvd hj_dvd
        have e : (n - i0) - (n - j) = j - i0 := by omega
        rw [e] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
    rw [Finset.sum_eq_single_of_mem i0 hi0 hz]
    exact h i0 hi0L hdvd
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi))]
    exact Nat.zero_le _
