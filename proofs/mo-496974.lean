import OMAStatements.S_mo_496974
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

-- Problem: Are all characteristic classes of G-bundles captured by finite subgroups?
-- (MathOverflow 496974)
-- Credit: @yhay81
-- A = [[a,b],[c,d]], ad - bc = 1, A^2 = 1: b (a + d) = c (a + d) = 0. If a + d = 0 then
-- a^2 + bc = 1 and -a^2 - bc = 1 give 2 = 0; so b = c = 0, ad = 1, a^2 = 1, A = ±1.

namespace OMA.P496974

theorem sol :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → A * A = 1 →
      A = 1 ∨ A = -1 := by
  intro A hA h
  have hd : A.det = 1 := hA.2
  rw [Matrix.det_fin_two] at hd
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have ht : A 0 0 + A 1 1 ≠ 0 := by
    intro ht
    have : (2 : ℂ) = 0 := by linear_combination (A 0 0) * ht - e00 - hd
    norm_num at this
  have hb : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.1 this).resolve_right ht
  have hc : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.1 this).resolve_right ht
  simp only [hb, hc, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at e00 e11 hd
  have ha : A 0 0 = 1 ∨ A 0 0 = -1 := by
    have : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  rcases ha with ha | ha
  · left
    have hd' : A 1 1 = 1 := by rw [ha, one_mul] at hd; exact hd
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd']
  · right
    have hd' : A 1 1 = -1 := by rw [ha] at hd; linear_combination -hd
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd']

end OMA.P496974

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := OMA.P496974.sol
