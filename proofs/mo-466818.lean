import OMAStatements.S_mo_466818
import Mathlib

open OMA.S_mo_466818

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  have r1 : (PresentedGroup.of 0 : Triangle237) ^ 2 = 1 := by
    show PresentedGroup.mk rels (FreeGroup.of 0) ^ 2 = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels])
  have r2 : (PresentedGroup.of 1 : Triangle237) ^ 3 = 1 := by
    show PresentedGroup.mk rels (FreeGroup.of 1) ^ 3 = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels])
  have r3 : ((PresentedGroup.of 0 : Triangle237) * PresentedGroup.of 1) ^ 7 = 1 := by
    show (PresentedGroup.mk rels (FreeGroup.of 0) * PresentedGroup.mk rels (FreeGroup.of 1)) ^ 7 = 1
    rw [← map_mul, ← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels])
  set x := f (PresentedGroup.of 0) with hxdef
  set y := f (PresentedGroup.of 1) with hydef
  have hx : x ^ 2 = 1 := by rw [hxdef, ← map_pow, r1, map_one]
  have hy : y ^ 3 = 1 := by rw [hydef, ← map_pow, r2, map_one]
  have hxy : (x * y) ^ 7 = 1 := by rw [hxdef, hydef, ← map_mul, ← map_pow, r3, map_one]
  have ex : x ^ 7 = x := by
    rw [show 7 = 2 * 3 + 1 from rfl, pow_succ, pow_mul, hx, one_pow, one_mul]
  have ey : y ^ 7 = y := by
    rw [show 7 = 3 * 2 + 1 from rfl, pow_succ, pow_mul, hy, one_pow, one_mul]
  have h7 : x * y = 1 := by rw [mul_pow, ex, ey] at hxy; exact hxy
  have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right h7
  have h3 : x ^ 3 = 1 := by rw [hyx, inv_pow, inv_eq_one] at hy; exact hy
  have hx1 : x = 1 := by
    calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, hx]; simp
  have hy1 : y = 1 := by rw [hyx, hx1, inv_one]
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · simpa using hx1
  · simpa using hy1
