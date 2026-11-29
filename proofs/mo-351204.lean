import OMAStatements.S_mo_351204
import Mathlib

namespace OMA.P351204

open Matrix

lemma core (a b c d a' b' c' d' : ℝ) (hA : a * d - b * c = 1) (hB : a' * d' - b' * c' = 1)
    (e11 : a * a' + b * c' + (a' * a + b' * c) = 0)
    (e12 : a * b' + b * d' + (a' * b + b' * d) = 0)
    (e21 : c * a' + d * c' + (c' * a + d' * c) = 0)
    (e22 : c * b' + d * d' + (c' * b + d' * d) = 0) : False := by
  have tA : a + d = 0 := by
    linear_combination (1/2 : ℝ) * (d' * e11 - c' * e12 - b' * e21 + a' * e22) - (a + d) * hB
  have tB : a' + d' = 0 := by
    linear_combination (1/2 : ℝ) * (d * e11 - c * e12 - b * e21 + a * e22) - (a' + d') * hA
  have hd : d = -a := by linarith
  have hd' : d' = -a' := by linarith
  subst hd hd'
  have s : b * c' + c * b' = -(2 * a * a') := by linarith
  have h2 : (b * c' + c * b') ^ 2 ≥ 4 * (b * c) * (b' * c') := by
    nlinarith [sq_nonneg (b * c' - c * b')]
  have bc : b * c = -1 - a ^ 2 := by linarith
  have bc' : b' * c' = -1 - a' ^ 2 := by linarith
  rw [s, bc, bc'] at h2
  nlinarith [sq_nonneg a, sq_nonneg a']

lemma core_int (a b c d a' b' c' d' : ℤ) (hA : a * d - b * c = 1) (hB : a' * d' - b' * c' = 1)
    (e11 : a * a' + b * c' + (a' * a + b' * c) = 0)
    (e12 : a * b' + b * d' + (a' * b + b' * d) = 0)
    (e21 : c * a' + d * c' + (c' * a + d' * c) = 0)
    (e22 : c * b' + d * d' + (c' * b + d' * d) = 0) : False :=
  core a b c d a' b' c' d' (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast e11)
    (by exact_mod_cast e12) (by exact_mod_cast e21) (by exact_mod_cast e22)

lemma ext_eqs {R : Type*} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R)
    (h : ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1) :
    (A : Matrix (Fin 2) (Fin 2) R) * B = -((B : Matrix (Fin 2) (Fin 2) R) * A) := by
  have hg : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
  have h3 : (((A * B * A⁻¹ * B⁻¹) * (B * A) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by rw [hg]
  rw [Matrix.SpecialLinearGroup.coe_mul (A * B * A⁻¹ * B⁻¹) (B * A), h,
    Matrix.SpecialLinearGroup.coe_mul B A, Matrix.SpecialLinearGroup.coe_mul A B] at h3
  simpa using h3.symm

lemma real_case (A B : SpecialLinearGroup (Fin 2) ℝ)
    (h : ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1) :
    False := by
  have hE := ext_eqs A B h
  have hdA := A.2
  have hdB := B.2
  rw [Matrix.det_fin_two] at hdA hdB
  have e11 := congrFun (congrFun hE 0) 0
  have e12 := congrFun (congrFun hE 0) 1
  have e21 := congrFun (congrFun hE 1) 0
  have e22 := congrFun (congrFun hE 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e11 e12 e21 e22
  exact core (A 0 0) (A 0 1) (A 1 0) (A 1 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1) hdA hdB
    (by linarith) (by linarith) (by linarith) (by linarith)

end OMA.P351204

open OMA.S_mo_351204 OMA.P351204

theorem OMA.solution : type_of% @OMA.S_mo_351204.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, h⟩
    have hE := ext_eqs A B h
    have hdA := A.2
    have hdB := B.2
    rw [Matrix.det_fin_two] at hdA hdB
    have e11 := congrFun (congrFun hE 0) 0
    have e12 := congrFun (congrFun hE 0) 1
    have e21 := congrFun (congrFun hE 1) 0
    have e22 := congrFun (congrFun hE 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e11 e12 e21 e22
    exact core_int (A 0 0) (A 0 1) (A 1 0) (A 1 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1) hdA hdB
      (by linarith) (by linarith) (by linarith) (by linarith)
  · rintro ⟨A, B, h⟩
    exact real_case A B h
