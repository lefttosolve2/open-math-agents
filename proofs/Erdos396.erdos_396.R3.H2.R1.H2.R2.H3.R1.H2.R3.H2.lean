import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3

/-! At most one of k + 1 consecutive integers is divisible by a prime p > k + 1. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3.H2 := by
  intro p k n B hp hkp hkn hB
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    have hzero : ∀ i ∈ range (k + 1), i ≠ i₀ → padicValNat p (n - i) = 0 := by
      intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvdi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (n - i) - (n - i₀) = i₀ - i := by omega
        have hdp : p ∣ i₀ - i := hsub ▸ Nat.dvd_sub hdvdi hdvd₀
        have := Nat.le_of_dvd (by omega) hdp
        omega
      · have hsub : (n - i₀) - (n - i) = i - i₀ := by omega
        have hdp : p ∣ i - i₀ := hsub ▸ Nat.dvd_sub hdvd₀ hdvdi
        have := Nat.le_of_dvd (by omega) hdp
        omega
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    exact hB i₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀))
  · push Not at hex
    have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
      fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le B
