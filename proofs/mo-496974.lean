import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hAA
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hAA 0) 0
  have e01 := congrFun (congrFun hAA 0) 1
  have e10 := congrFun (congrFun hAA 1) 0
  have e11 := congrFun (congrFun hAA 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true] at e00 e01 e10 e11
  by_cases hs : A 0 0 + A 1 1 = 0
  · exfalso
    have h1 : A 1 1 = -A 0 0 := by linear_combination hs
    rw [h1] at hdet e11
    have : (2 : ℂ) = 0 := by linear_combination (-1 : ℂ) * e00 - hdet
    norm_num at this
  · have hb : A 0 1 = 0 := by
      have h1 : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 h1).resolve_right hs
    have hc : A 1 0 = 0 := by
      have h1 : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.1 h1).resolve_right hs
    rw [hb, hc] at hdet e00 e11
    have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e00
    have had : A 0 0 = A 1 1 := by
      have h1 : A 0 0 * (A 0 0 - A 1 1) = 0 := by linear_combination e00 - hdet
      have h0 : A 0 0 ≠ 0 := by
        intro h0
        rw [h0] at e00
        norm_num at e00
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h0)
    rcases mul_eq_zero.1 ha with h | h
    · left
      have h00 : A 0 0 = 1 := sub_eq_zero.1 h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, h00, ← had]
    · right
      have h00 : A 0 0 = -1 := eq_neg_of_add_eq_zero_left h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, h00, ← had]
