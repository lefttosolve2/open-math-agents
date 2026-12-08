import OMAStatements.S_mo_43925
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

open OMA.S_mo_43925
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_43925.main := by
  intro K _ _ p
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h5 : (5 : K) = 1 := by
    calc
      (5 : K) = 2 + 2 + 1 := by norm_num
      _ = 1 := by simp [h2]
  have ne01 : (0 : Fin 2) ≠ 1 := by decide
  have ne10 : (1 : Fin 2) ≠ 0 := by decide
  have hf : eval p (f K) = p 0 ^ 5 + p 1 ^ 5 + p 0 * p 1 + (p 0 * p 1) ^ 2 := by
    simp [f]
  have hx : eval p (pderiv 0 (f K)) = p 0 ^ 4 + p 1 := by
    simp [f, pderiv_pow, pderiv_mul, pderiv_X_of_ne ne10, h2, h5]
  have hy : eval p (pderiv 1 (f K)) = p 1 ^ 4 + p 0 := by
    simp [f, pderiv_pow, pderiv_mul, pderiv_X_of_ne ne01, h2, h5]
  rw [hf, hx, hy]
  simp only [CharTwo.add_eq_zero]
  constructor
  · rintro ⟨h, hxy, hyx⟩
    have hxy5 : p 0 ^ 5 = p 0 * p 1 := by
      rw [← hxy]
      ring
    have hyx5 : p 1 ^ 5 = p 0 * p 1 := by
      rw [← hyx]
      ring
    rw [hxy5, hyx5, CharTwo.add_self_eq_zero, zero_add] at h
    have hm : (p 0 * p 1) * (1 + p 0 * p 1) = 0 := by
      calc
        _ = p 0 * p 1 + (p 0 * p 1) ^ 2 := by ring
        _ = 0 := CharTwo.add_eq_zero.mpr h
    rcases mul_eq_zero.mp hm with hz | ho
    · have hz5 : p 0 ^ 5 = 0 := hxy5.trans hz
      have hz0 : p 0 = 0 := (pow_eq_zero_iff (by decide : (5 : ℕ) ≠ 0)).mp hz5
      left
      exact ⟨hz0, by rw [← hxy, hz0]; norm_num⟩
    · have ho' := CharTwo.add_eq_zero.mp ho
      exact Or.inr ⟨hxy5.trans ho'.symm, hxy.symm⟩
  · rintro (⟨h0, h1⟩ | ⟨h5', h1⟩)
    · simp [h0, h1]
    · have h4 : p 1 ^ 4 = p 0 := by
        rw [h1]
        calc
          _ = p 0 * (p 0 ^ 5) ^ 3 := by ring
          _ = p 0 := by simp [h5']
      have hm : p 0 * p 1 = 1 := by
        rw [h1, ← pow_succ', h5']
      have h15 : p 1 ^ 5 = 1 := by
        rw [pow_succ, h4, hm]
      exact ⟨by rw [h5', h15, hm, CharTwo.add_self_eq_zero]; simp,
        h1.symm, h4⟩
