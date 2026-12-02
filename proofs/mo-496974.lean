import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hA2
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun hA2 0) 0
  have h01 := congrFun (congrFun hA2 0) 1
  have h10 := congrFun (congrFun hA2 1) 0
  have h11 := congrFun (congrFun hA2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have htr : A 0 0 + A 1 1 ≠ 0 := by
    intro h
    have hd : A 1 1 = -A 0 0 := by linear_combination h
    rw [hd] at hdet
    have h2 : (2 : ℂ) = 0 := by linear_combination (-1 : ℂ) * h00 - hdet
    norm_num at h2
  have hb : A 0 1 = 0 := by
    have h2 : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
    exact (mul_eq_zero.mp h2).resolve_right htr
  have hc : A 1 0 = 0 := by
    have h2 : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination h10
    exact (mul_eq_zero.mp h2).resolve_right htr
  rw [hb, hc] at h00 h11 hdet
  have had : A 1 1 = A 0 0 := by linear_combination (A 0 0) * hdet - (A 1 1) * h00
  have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination h00
  rcases mul_eq_zero.mp ha with h1 | h1
  · left
    have ha1 : A 0 0 = 1 := by linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, had]
  · right
    have ha1 : A 0 0 = -1 := by linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, had]
