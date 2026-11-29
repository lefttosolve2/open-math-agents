import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1
-- Credit: @trnorga

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  by_cases h : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hd⟩ := h
    refine ⟨i, hi, ?_⟩
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      have hj' := mem_range.1 hj
      rcases Nat.lt_or_gt_of_ne hji with hlt | hlt
      · have : p ∣ (n - j) - (n - i) := Nat.dvd_sub hdj hd
        rw [show n - j - (n - i) = i - j by omega] at this
        have := Nat.le_of_dvd (by omega) this; omega
      · have : p ∣ (n - i) - (n - j) := Nat.dvd_sub hd hdj
        rw [show n - i - (n - j) = j - i by omega] at this
        have := Nat.le_of_dvd (by omega) this; omega
    · intro hi'; exact absurd (mem_range.2 (by omega)) hi'
  · push Not at h
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Finset.sum_eq_zero fun j hj => padicValNat.eq_zero_of_not_dvd (h j (by
      have := mem_range.1 hj; omega)), padicValNat.eq_zero_of_not_dvd (h 0 (Nat.zero_le _))]
