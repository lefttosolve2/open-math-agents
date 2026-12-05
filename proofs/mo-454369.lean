import OMAStatements.S_mo_454369
import Mathlib


open Real Complex in
theorem T4_eq (n : ℤ) : (((-1 : ℝ) ^ n * Real.exp (-Real.pi) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ) =
    jacobiTheta₂_term n (1 / 2) I := by
  rw [← Real.exp_mul, jacobiTheta₂_term]
  push_cast
  have h1 : cexp (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * I) = cexp (n * (π * I)) * cexp (-π * n ^ 2) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

open Real Complex in
theorem T2_eq (n : ℤ) : ((Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) =
    cexp (-π / 4) * jacobiTheta₂_term n (I / 2) I := by
  rw [← Real.exp_mul, jacobiTheta₂_term]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem T2_pos_sum : Summable (fun n : ℤ => Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
  rw [← Complex.summable_ofReal]
  simp_rw [T2_eq]
  exact ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).mul_left _

open Real Complex in
theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  rw [Real.sqrt_one, mul_one]
  have h4 : ((OMA.S_mo_454369.theta4 (Real.exp (-Real.pi)) : ℝ) : ℂ) = jacobiTheta₂ (1 / 2) I := by
    unfold OMA.S_mo_454369.theta4
    rw [Complex.ofReal_tsum]
    simp_rw [T4_eq]
    rfl
  have h2 : ((OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) : ℝ) : ℂ) = cexp (-π / 4) * jacobiTheta₂ (I / 2) I := by
    unfold OMA.S_mo_454369.theta2
    rw [Complex.ofReal_tsum]
    simp_rw [T2_eq]
    rw [tsum_mul_left]
    rfl
  have hfe : jacobiTheta₂ (1 / 2) I = cexp (-π / 4) * jacobiTheta₂ (I / 2) I := by
    rw [jacobiTheta₂_functional_equation]
    have e1 : (-I * I) = 1 := by rw [neg_mul, I_mul_I, neg_neg]
    have e2 : (1 / 2 : ℂ) / I = -(I / 2) := by field_simp; rw [I_sq]; ring
    have e3 : (-1 : ℂ) / I = I := by rw [div_eq_iff I_ne_zero, I_mul_I]
    have e4 : -π * I * (1 / 2 : ℂ) ^ 2 / I = -π / 4 := by field_simp; ring
    rw [e1, e2, e3, e4, jacobiTheta₂_neg_left, Complex.one_cpow]
    ring
  have heq : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi)) = OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) := by
    exact_mod_cast h4.trans (hfe.trans h2.symm)
  have hpos : 0 < OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) := by
    unfold OMA.S_mo_454369.theta2
    exact T2_pos_sum.tsum_pos (fun n => by positivity) 0 (by positivity)
  rw [heq, div_self hpos.ne', sub_self]
