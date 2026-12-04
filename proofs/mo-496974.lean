import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h2
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun h2 0) 0
  have e01 := congrFun (congrFun h2 0) 1
  have e10 := congrFun (congrFun h2 1) 0
  have e11 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hs : A 0 0 + A 1 1 ≠ 0 := by
    intro hs
    have h3 : A 0 0 * (A 0 0 + A 1 1) = 2 := by linear_combination e00 + hdet
    rw [hs, mul_zero] at h3
    norm_num at h3
  have hb : A 0 1 = 0 := by
    have h3 : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp h3).resolve_right hs
  have hc : A 1 0 = 0 := by
    have h3 : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp h3).resolve_right hs
  have had : A 1 1 = A 0 0 := by
    have h3 : (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 := by linear_combination e00 - e11
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hs)).symm
  have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by
    rw [hb] at e00
    linear_combination e00
  rcases mul_eq_zero.mp ha with h | h
  · left
    have h1 : A 0 0 = 1 := sub_eq_zero.mp h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, had, hb, hc]
  · right
    have h1 : A 0 0 = -1 := eq_neg_of_add_eq_zero_left h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, had, hb, hc]
