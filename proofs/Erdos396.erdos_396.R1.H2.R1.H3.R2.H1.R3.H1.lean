import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3.H1 := by
  intro k n p m _hp hkn hkp hm
  by_cases hex : ∃ i₀ ∈ Finset.range (k + 1), padicValNat p (n - i₀) ≠ 0
  · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hi₀_dvd : p ∣ n - i₀ := by
      by_contra hnd
      exact hi₀_ne (padicValNat.eq_zero_of_not_dvd hnd)
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (n - i₀) := by
      refine Finset.sum_eq_single i₀ ?_ (fun h => absurd hi₀_mem h)
      intro j hj_mem hj_ne
      by_contra hj_val
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hj_dvd : p ∣ n - j := by
        by_contra hnd
        exact hj_val (padicValNat.eq_zero_of_not_dvd hnd)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hsub : (n - j) - (n - i₀) = i₀ - j := by omega
        have hd : p ∣ i₀ - j := hsub ▸ Nat.dvd_sub hj_dvd hi₀_dvd
        have hle : p ≤ i₀ - j := Nat.le_of_dvd (by omega) hd
        omega
      · have hsub : (n - i₀) - (n - j) = j - i₀ := by omega
        have hd : p ∣ j - i₀ := hsub ▸ Nat.dvd_sub hi₀_dvd hj_dvd
        have hle : p ≤ j - i₀ := Nat.le_of_dvd (by omega) hd
        omega
    rw [hsum]
    exact hm i₀ hi₀_le
  · push_neg at hex
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero hex
    rw [hsum]
    exact Nat.zero_le m
