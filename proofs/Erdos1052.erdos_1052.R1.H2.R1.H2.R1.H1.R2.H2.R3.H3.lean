import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3.H3 := by
  intro a p r ha hp hr hne hdvd
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have h2not : ¬ 2 ∣ 2 ^ (k + 1) + 1 := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hp2 : p ≠ 2 := by rintro rfl; exact h2not ((dvd_mul_right 2 r).trans hdvd)
  have hr2 : r ≠ 2 := by rintro rfl; exact h2not ((dvd_mul_left 2 p).trans hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ (k + 1) + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_trichotomy p r with hlt | rfl | hgt
  · rw [min_eq_left (le_of_lt hlt)]; nlinarith
  · exact absurd rfl hne
  · rw [min_eq_right (le_of_lt hgt)]; nlinarith
