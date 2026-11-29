import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro k n p m hp hkn hkp hm
  by_cases hex : ∃ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≠ 0
  · obtain ⟨i₀, hi₀, hne₀⟩ := hex
    have hzero : ∀ i ∈ Finset.range (k + 1), i ≠ i₀ → padicValNat p (n - i) = 0 := by
      intro i hi hne
      by_contra hnei
      have hdvd₀ : p ∣ n - i₀ := by
        by_contra hnd
        exact hne₀ (padicValNat.eq_zero_of_not_dvd hnd)
      have hdvdi : p ∣ n - i := by
        by_contra hnd
        exact hnei (padicValNat.eq_zero_of_not_dvd hnd)
      rw [Finset.mem_range] at hi₀ hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hadd : (n - i₀) + (i₀ - i) = n - i := by omega
        have hd : p ∣ i₀ - i := (Nat.dvd_add_right hdvd₀).mp (hadd.symm ▸ hdvdi)
        have hle : p ≤ i₀ - i := Nat.le_of_dvd (by omega) hd
        omega
      · have hadd : (n - i) + (i - i₀) = n - i₀ := by omega
        have hd : p ∣ i - i₀ := (Nat.dvd_add_right hdvdi).mp (hadd.symm ▸ hdvd₀)
        have hle : p ≤ i - i₀ := Nat.le_of_dvd (by omega) hd
        omega
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    exact hm i₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀))
  · push_neg at hex
    rw [Finset.sum_eq_zero hex]
    exact Nat.zero_le m
