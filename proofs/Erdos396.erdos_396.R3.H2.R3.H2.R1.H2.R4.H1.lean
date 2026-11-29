import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  by_cases hex : ∃ i₀ ∈ Finset.range (k + 1), padicValNat p (n - i₀) ≠ 0
  · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hp_dvd₀ : p ∣ n - i₀ := by
      by_contra hnd
      exact hi₀_ne (padicValNat.eq_zero_of_not_dvd hnd)
    have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i₀ → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hp_dvdj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (n - j) - (n - i₀) = i₀ - j := by omega
        have hd : p ∣ i₀ - j := by
          rw [← hdiff]
          exact Nat.dvd_sub hp_dvdj hp_dvd₀
        have hpos : 0 < i₀ - j := by omega
        have := Nat.le_of_dvd hpos hd
        omega
      · have hdiff : (n - i₀) - (n - j) = j - i₀ := by omega
        have hd : p ∣ j - i₀ := by
          rw [← hdiff]
          exact Nat.dvd_sub hp_dvd₀ hp_dvdj
        have hpos : 0 < j - i₀ := by omega
        have := Nat.le_of_dvd hpos hd
        omega
    exact ⟨i₀, hi₀_le, Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀_mem h)⟩
  · have hall : ∀ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 :=
      fun j hj => Classical.not_not.mp (fun hne => hex ⟨j, hj, hne⟩)
    refine ⟨0, Nat.zero_le k, ?_⟩
    rw [Finset.sum_eq_zero hall, hall 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
