import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp hm
  have : Fact p.Prime := Fact.mk hp
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hdvd⟩ := hex
    have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
    have hsum : ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = padicValNat p (n - i) := by
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 : p ∣ (n - j) - (n - i) := Nat.dvd_sub hd hdvd
          have h2 : (n - j) - (n - i) = i - j := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
        · have h1 : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdvd hd
          have h2 : (n - i) - (n - j) = j - i := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
      · intro hni
        exact absurd hi hni
    rw [hsum]
    exact hm i hik
  · have hzero : ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hex ⟨j, hj, hd⟩
    rw [hzero]
    exact Nat.zero_le m
