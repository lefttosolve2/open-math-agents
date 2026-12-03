import OMAStatements.S_mo_466818
import Mathlib
open OMA.S_mo_466818 in
theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  have r0 : (PresentedGroup.of 0 : Triangle237) ^ 2 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 0 ^ 2) (by simp [rels])
    rw [map_pow] at this; exact this
  have r1 : (PresentedGroup.of 1 : Triangle237) ^ 3 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 1 ^ 3) (by simp [rels])
    rw [map_pow] at this; exact this
  have r2 : (PresentedGroup.of 0 * PresentedGroup.of 1 : Triangle237) ^ 7 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels)
      (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 7) (by simp [rels])
    rw [map_pow, map_mul] at this; exact this
  set a := f (PresentedGroup.of 0) with ha
  set b := f (PresentedGroup.of 1) with hb
  have ha2 : a ^ 2 = 1 := by rw [ha, ← map_pow, r0, map_one]
  have hb3 : b ^ 3 = 1 := by rw [hb, ← map_pow, r1, map_one]
  have hab7 : (a * b) ^ 7 = 1 := by rw [ha, hb, ← map_mul, ← map_pow, r2, map_one]
  have ha7 : a ^ 7 = a := by
    rw [show 7 = 2 * 3 + 1 by rfl, pow_succ, pow_mul, ha2, one_pow, one_mul]
  have hb7 : b ^ 7 = b := by
    rw [show 7 = 3 * 2 + 1 by rfl, pow_succ, pow_mul, hb3, one_pow, one_mul]
  have hab : a * b = 1 := by rw [← ha7, ← hb7, ← mul_pow, hab7]
  have hbinv : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have ha3 : a ^ 3 = 1 := by
    have : (a⁻¹) ^ 3 = 1 := by rw [← hbinv]; exact hb3
    rwa [inv_pow, inv_eq_one] at this
  have ha1 : a = 1 := by
    rw [show a = a ^ 3 * (a ^ 2)⁻¹ by group, ha3, ha2]; simp
  have hb1 : b = 1 := by rw [hbinv, ha1, inv_one]
  apply PresentedGroup.ext
  intro x
  fin_cases x
  · simpa using ha1
  · simpa using hb1
