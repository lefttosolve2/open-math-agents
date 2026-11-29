import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H2.R2.H2` -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H2 := by
  intro k n p m hp hkn hkp hle
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hidvd⟩ := hex
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hzero : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
      intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hjdvd
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hdiff : (n - j) - (n - i) = i - j := by omega
        have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
        have hle' := Nat.le_of_dvd (by omega : 0 < i - j) hd; omega
      · have hdiff : (n - i) - (n - j) = j - i := by omega
        have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
        have hle' := Nat.le_of_dvd (by omega : 0 < j - i) hd; omega
    rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
    exact hle i hik
  · push Not at hex
    have hsum0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    omega
