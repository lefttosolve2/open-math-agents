import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

open Finset

/-- Two multiples of a prime inside a window shorter than the prime are the same index. -/
private lemma unique_hit {k n p : ℕ} (_hp : p.Prime) (hkn : k < n) (hkp : k + 1 < p)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hdi : p ∣ n - i) (hdj : p ∣ n - j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (n - i) - (n - j) = j - i := by omega
    obtain ⟨a, ha⟩ := hdi
    obtain ⟨b, hb⟩ := hdj
    have hmul : (n - i) - (n - j) = p * (a - b) := by
      rw [ha, hb, ← Nat.mul_sub_left_distrib]
    have hdvd : p ∣ j - i := by
      rw [← hdiff, hmul]
      exact dvd_mul_right p (a - b)
    have hpos : 0 < j - i := by omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  · have hdiff : (n - j) - (n - i) = i - j := by omega
    obtain ⟨a, ha⟩ := hdi
    obtain ⟨b, hb⟩ := hdj
    have hmul : (n - j) - (n - i) = p * (b - a) := by
      rw [ha, hb, ← Nat.mul_sub_left_distrib]
    have hdvd : p ∣ i - j := by
      rw [← hdiff, hmul]
      exact dvd_mul_right p (b - a)
    have hpos : 0 < i - j := by omega
    have := Nat.le_of_dvd hpos hdvd
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp hle
  classical
  by_cases hex : ∃ i ∈ range (k + 1), 0 < padicValNat p (n - i)
  · obtain ⟨i, hi, hpos⟩ := hex
    have hik : i ≤ k := by
      rw [mem_range] at hi
      omega
    have hzero : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hjk : j ≤ k := by
        rw [mem_range] at hj
        omega
      by_contra hnz
      have hposj : 0 < padicValNat p (n - j) := by omega
      have hdi : p ∣ n - i := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat p (n - i))
      have hdj : p ∣ n - j := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat p (n - j))
      exact hne (unique_hit hp hkn hkp hjk hik hdj hdi)
    rw [sum_eq_single_of_mem i hi hzero]
    exact hle i hik
  · push Not at hex
    rw [sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (hex i hi))]
    exact Nat.zero_le m
