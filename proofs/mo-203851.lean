import OMAStatements.S_mo_203851
import Mathlib

open Complex

lemma OMA.alg (T P p G G' S C a b : ℂ) (hT : T ≠ 0) (hP : P ≠ 0) (hp : p ≠ 0)
    (ha : a ≠ 0)
    (A : b = 2 * (T * P)⁻¹ * G * C * a) (B : a = 2 * (T * P / (2 * p)) * G' * S * b) :
    (T * P)⁻¹ * G * a ^ 2 * C = S * (T * P / (2 * p) * G' * b ^ 2) := by
  have h := B
  rw [A] at h
  have h2 : a * (2 * G * G' * S * C) = p * (2 * (T * P / (2 * p)) * G' * S * (2 * (T * P)⁻¹ * G * C * a)) := by
    field_simp
  rw [← h] at h2
  have R : 2 * G * G' * S * C = p := by
    apply mul_left_cancel₀ ha
    rw [h2]; ring
  subst R
  have hG : G ≠ 0 := by rintro rfl; simp at hp
  have hG' : G' ≠ 0 := by rintro rfl; simp at hp
  have hS : S ≠ 0 := by rintro rfl; simp at hp
  have hC : C ≠ 0 := by rintro rfl; simp at hp
  rw [B, A]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s h1 h2 hz hz' hcos
  have hs1 : s ≠ 1 := by simpa using h2 0
  have hs0 : s ≠ 0 := by simpa using h1 0
  have A := riemannZeta_one_sub h1 hs1
  have h1' : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n hn
    apply h2 n
    linear_combination -hn
  have hs1' : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have B := riemannZeta_one_sub h1' hs1'
  rw [sub_sub_cancel] at B
  have e2 : -(1 - s) = s - 1 := by ring
  have e3 : cos ((Real.pi : ℂ) * (1 - s) / 2) = sin ((Real.pi : ℂ) * s / 2) := by
    rw [← Complex.cos_pi_div_two_sub]; congr 1; ring
  rw [e2, e3] at B
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hT : (2 : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff]
  have hP : (Real.pi : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hpi]
  have f1 : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by rw [cpow_sub _ _ h2ne, cpow_one]
  have f2 : (Real.pi : ℂ) ^ (-s) = ((Real.pi : ℂ) ^ s)⁻¹ := cpow_neg _ _
  have f3 : (Real.pi : ℂ) ^ (s - 1) = (Real.pi : ℂ) ^ s / Real.pi := by
    rw [cpow_sub _ _ hpi, cpow_one]
  have m : ∀ w : ℂ, (2 * (Real.pi : ℂ)) ^ w = (2 : ℂ) ^ w * (Real.pi : ℂ) ^ w := by
    intro w
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le w
    simpa using this
  have f4 : (2 * (Real.pi : ℂ)) ^ (-s) = ((2 : ℂ) ^ s * (Real.pi : ℂ) ^ s)⁻¹ := by
    rw [cpow_neg, m]
  have f5 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ s / (2 * Real.pi) := by
    rw [e2, cpow_sub _ _ (mul_ne_zero h2ne hpi), cpow_one, m]
  have hG' : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1'
  have f5' : (2 * (Real.pi : ℂ)) ^ (s - 1) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ s / (2 * Real.pi) := by rw [← e2, f5]
  have hden : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) * riemannZeta (1 - s) ^ 2 ≠ 0 := by
    rw [f5]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hT hP) (mul_ne_zero h2ne hpi)) hG')
      (pow_ne_zero 2 hz')
  rw [f4] at A
  rw [f5'] at B
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hz', f3]
    conv_lhs => rw [B]
    field_simp
  · rw [div_eq_iff hz, f1, f2]
    conv_lhs => rw [A]
    field_simp
  · unfold OMA.S_mo_203851.Psi
    rw [Complex.tan_eq_sin_div_cos, div_eq_div_iff hden hcos, f4, f5]
    exact OMA.alg _ _ _ _ _ _ _ _ _ hT hP hpi hz A B
