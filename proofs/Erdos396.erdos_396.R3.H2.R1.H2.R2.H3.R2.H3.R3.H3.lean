import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H3 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hd⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => padicValNat.eq_zero_of_not_dvd fun hd' => ?_]
    · exact h i (by simp at hi; omega) hd
    simp at hi hj
    have h1 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd hd') (by omega)
    have h2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd' hd) (by omega)
    omega
  · simp only [not_exists, not_and] at hex
    have hzero : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le m
