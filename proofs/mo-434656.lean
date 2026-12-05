import OMAStatements.S_mo_434656
import Mathlib

/-!
# Invertibility of FFT polynomial folding modulo `X ^ (2 * n) - C (s ^ 2)` (MathOverflow 434656)

Given `n > 0`, `s ≠ 0` in `ℂ`, and `P, Q : ℂ[X]` having equal remainders modulo both
`X ^ n + C s` and `X ^ n - C s`, we show both factors divide `P - Q`, hence their product
`X ^ (2 * n) - C (s ^ 2)` divides `P - Q`, forcing `P %ₘ (X ^ (2 * n) - C (s ^ 2)) =
Q %ₘ (X ^ (2 * n) - C (s ^ 2))`.
-/

open Polynomial

private lemma dvd_sub_of_modByMonic_eq {P Q d : ℂ[X]} (h : P %ₘ d = Q %ₘ d) : d ∣ P - Q := by
  refine ⟨P /ₘ d - Q /ₘ d, ?_⟩
  have hP := modByMonic_add_div P d
  have hQ := modByMonic_add_div Q d
  conv_lhs => rw [← hP, ← hQ, h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  let f : ℂ[X] := X ^ n + C s
  let g : ℂ[X] := X ^ n - C s
  let h : ℂ[X] := X ^ (2 * n) - C (s ^ 2)
  have hf_dvd : f ∣ P - Q := dvd_sub_of_modByMonic_eq h1
  have hg_dvd : g ∣ P - Q := dvd_sub_of_modByMonic_eq h2
  have hh_eq : h = f * g := by
    dsimp [f, g, h]
    rw [two_mul, pow_add, map_pow]
    ring
  have hfg_diff : f - g = C (2 * s) := by
    dsimp [f, g]
    rw [map_mul, map_ofNat]
    ring
  have h2s_ne : (2 * s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs
  have hbez : C (2 * s)⁻¹ * (f - g) = 1 := by
    rw [hfg_diff, ← map_mul, inv_mul_cancel₀ h2s_ne, map_one]
  have hh_dvd : h ∣ P - Q := by
    rw [hh_eq]
    have hmul1 : f * g ∣ f * (P - Q) := mul_dvd_mul_left f hg_dvd
    have hmul2 : f * g ∣ g * (P - Q) := by
      rw [mul_comm f g]
      exact mul_dvd_mul_left g hf_dvd
    have hcomb : f * g ∣ (f - g) * (P - Q) := by
      rw [sub_mul]
      exact dvd_sub hmul1 hmul2
    have hscaled : f * g ∣ C (2 * s)⁻¹ * ((f - g) * (P - Q)) := dvd_mul_of_dvd_right hcomb _
    rwa [← mul_assoc, hbez, one_mul] at hscaled
  obtain ⟨R, hR⟩ := hh_dvd
  have hh_monic : h.Monic := monic_X_pow_sub_C (s ^ 2) (by omega)
  have hh_deg : 0 < h.natDegree := by
    dsimp [h]
    rw [natDegree_X_pow_sub_C]
    omega
  by_contra hne
  have hsub_ne : P %ₘ h - Q %ₘ h ≠ 0 := sub_ne_zero.mpr hne
  have hP := modByMonic_add_div P h
  have hQ := modByMonic_add_div Q h
  have hdvd_rem : h ∣ P %ₘ h - Q %ₘ h := by
    refine ⟨R - (P /ₘ h - Q /ₘ h), ?_⟩
    linear_combination hP - hQ + hR
  have hdeg_le : h.natDegree ≤ (P %ₘ h - Q %ₘ h).natDegree :=
    natDegree_le_of_dvd hdvd_rem hsub_ne
  have hdeg_lt1 : (P %ₘ h).degree < h.degree := degree_modByMonic_lt P hh_monic
  have hdeg_lt2 : (Q %ₘ h).degree < h.degree := degree_modByMonic_lt Q hh_monic
  have hdeg_sub : (P %ₘ h - Q %ₘ h).degree < (h.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hh_monic.ne_zero]
    exact (degree_sub_le _ _).trans_lt (max_lt hdeg_lt1 hdeg_lt2)
  have hnat_lt : (P %ₘ h - Q %ₘ h).natDegree < h.natDegree := by
    exact natDegree_lt_iff_degree_lt hsub_ne |>.mpr hdeg_sub
  omega
