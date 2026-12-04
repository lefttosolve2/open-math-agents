import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H3 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    rw [Finset.mem_range] at hi0
    rw [Finset.sum_eq_single i0]
    · exact h i0 (by omega) hd0
    · intro i hi hne
      rw [Finset.mem_range] at hi
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h3 : p ∣ (n - i) - (n - i0) := Nat.dvd_sub hd hd0
        have h4 : (n - i) - (n - i0) = i0 - i := by omega
        rw [h4] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      · have h3 : p ∣ (n - i0) - (n - i) := Nat.dvd_sub hd0 hd
        have h4 : (n - i0) - (n - i) = i - i0 := by omega
        rw [h4] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
    · intro hi
      exact absurd (Finset.mem_range.mpr hi0) hi
  · push_neg at hex
    rw [Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi))]
    exact Nat.zero_le m
