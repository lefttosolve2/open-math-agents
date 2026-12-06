import OMAStatements.S_mo_251723
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hd
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  have e11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hd
  have htr : M 0 0 + M 1 1 = 0 := by
    by_contra ht
    have hb : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right ht
    have hc : M 1 0 = 0 := by
      have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right ht
    apply ht
    have : (M 0 0 + M 1 1) ^ 2 = 0 := by
      rw [hb] at e00 hd; rw [hc] at e11
      linear_combination e00 + e11 + 2 * hd
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two]
    have h1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := hd
    rw [Matrix.trace_fin_two, htr, Matrix.det_fin_two, h1]
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.one_apply]
    linear_combination hd - htr
  · rw [Matrix.det_fin_two]
    simp [Matrix.add_apply, Matrix.one_apply]
    linear_combination hd + htr
