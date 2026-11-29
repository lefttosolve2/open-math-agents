import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4
-- Credit: @diesimones
-- H1 := ∀ n k p : ℕ, p.Prime → k < n → k + 1 < p →     ∃ i ≤ k, ∑ j ∈ range (k + 1), padicValNat p (n - j) = padicValNat p (n - i)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  have key : ∀ i ≤ k, ∀ j ≤ k, p ∣ n - i → p ∣ n - j → i = j := by
    intro i hi j hj hi' hj'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hi' hj'
      have e : (n - i) - (n - j) = j - i := by omega
      rw [e] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : p ∣ (n - j) - (n - i) := Nat.dvd_sub hj' hi'
      have e : (n - j) - (n - i) = i - j := by omega
      rw [e] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  by_cases h : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hpi⟩ := h
    refine ⟨i, hi, ?_⟩
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact padicValNat.eq_zero_of_not_dvd (fun hd => hji (key j hj' i hi hd hpi))
    · intro hi'
      exact absurd (Finset.mem_range.mpr (by omega)) hi'
  · push_neg at h
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [padicValNat.eq_zero_of_not_dvd (h 0 (Nat.zero_le _))]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    exact padicValNat.eq_zero_of_not_dvd (h j hj')
