import OMAStatements.S_mo_434656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  open Polynomial in
  intro n s hn hs P Q hP hQ
  let A : ℂ[X] := X ^ n + C s
  let B : ℂ[X] := X ^ n - C s
  have hdiff (R : ℂ[X]) (h : P %ₘ R = Q %ₘ R) : R ∣ P - Q := by
    have ha := dvd_modByMonic_sub Q R
    have hb := dvd_modByMonic_sub P R
    rw [← h] at ha
    simpa only [sub_sub_sub_cancel_left] using dvd_sub ha hb
  have hc : IsCoprime A B := by
    refine ⟨C ((2*s)⁻¹),-C ((2*s)⁻¹),?_⟩
    have he : A - B = C (2*s) := by
      simp only [A,B,two_mul,map_add]
      ring
    rw [neg_mul,← sub_eq_add_neg,← mul_sub,he,← map_mul,inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs),map_one]
  have hprod : A * B = X ^ (2*n) - C (s^2) := by
    rw [Nat.mul_comm 2 n,pow_mul,map_pow]
    simp only [A,B]
    ring
  apply modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ (by omega))
  rw [← hprod]
  exact hc.mul_dvd (hdiff A hP) (hdiff B hQ)
