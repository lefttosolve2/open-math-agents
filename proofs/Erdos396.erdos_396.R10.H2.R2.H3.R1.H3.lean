import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H3 := by
  intro k n p hkn hp hkp hne
  rw [Nat.descFactorial_eq_prod_range] at hne ⊢
  rw [Nat.factorization_prod (fun i hi => by rw [mem_range] at hi; omega)] at hne ⊢
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply] at hne ⊢
  obtain ⟨i0, hi0, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mem_range] at hi0
  have hd : p ∣ n - i0 := Nat.dvd_of_factorization_pos hv
  refine ⟨i0, by omega, hd, ?_⟩
  apply Finset.sum_eq_single i0
  · intro i hi hii0
    rw [mem_range] at hi
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdi
    rcases lt_or_gt_of_ne hii0 with h | h
    · have h1 := Nat.dvd_sub hdi hd
      rw [show (n - i) - (n - i0) = i0 - i by omega] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := Nat.dvd_sub hd hdi
      rw [show (n - i0) - (n - i) = i - i0 by omega] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
  · intro h
    exact absurd (mem_range.mpr hi0) h
