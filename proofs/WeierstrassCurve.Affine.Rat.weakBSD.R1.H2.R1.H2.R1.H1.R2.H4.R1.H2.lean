import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1
import Mathlib


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro A _ _
  refine ⟨Nat.card A, ?_⟩
  intro p hp hlt x hx
  have hdiv := (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  rcases (Nat.dvd_prime hp).1 hdiv with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h
  · have hd := addOrderOf_dvd_natCard x
    rw [h] at hd
    exact ((Nat.le_of_dvd Nat.card_pos hd).not_gt hlt).elim
