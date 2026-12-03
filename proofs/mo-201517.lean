import OMAStatements.S_mo_201517
import Mathlib

open OMA.S_mo_201517

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s hs0 hs
  have hs1 : s 1 = f 1 := by
    have h := hs 1 (by decide)
    rw [show Finset.Icc 1 1 = {1} by decide] at h
    simpa [hs0] using h
  have hs2 : s 2 = (1 / 2 : K) * (f 1 * s 1 + t * f 2) := by
    have h := hs 2 (by decide)
    rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
    simpa [hs0] using h
  have hs3 : s 3 = (1 / 3 : K) * (f 1 * s 2 + t * f 2 * s 1 + t ^ 2 * f 3) := by
    have h := hs 3 (by decide)
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
    simpa [hs0, add_assoc] using h
  have hs4 : s 4 = (1 / 4 : K) * (f 1 * s 3 + t * f 2 * s 2 + t ^ 2 * f 3 * s 1 + t ^ 3 * f 4) := by
    have h := hs 4 (by decide)
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
    simpa [hs0, add_assoc] using h
  rw [hs4, hs3, hs2, hs1]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.lt_def]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  field_simp [h2, h3, h4]
  ring
