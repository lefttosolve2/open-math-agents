import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2 := by
  intro M d hM p hp hpM
  have hpM' : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
  have h1 : (p : ℤ) ^ 3 ∣ 1 - d := (pow_dvd_pow_of_dvd hpM' 3).trans hM
  refine ⟨fun hpd => ?_, 1, ?_⟩
  · have h2 : (p : ℤ) ∣ 1 - d :=
      (dvd_pow_self (p : ℤ) (by norm_num : (3 : ℕ) ≠ 0)).trans h1
    have h3 : (p : ℤ) ∣ 1 := by
      have h5 := dvd_add h2 hpd
      rwa [sub_add_cancel] at h5
    have h4 : p ∣ 1 := by exact_mod_cast h3
    exact hp.not_dvd_one h4
  · rw [one_pow]
    exact h1
