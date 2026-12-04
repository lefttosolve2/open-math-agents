import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hsq
  obtain ⟨_, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hA
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hsq 0) 0
  have e01 := congrFun (congrFun hsq 0) 1
  have e10 := congrFun (congrFun hsq 1) 0
  have e11 := congrFun (congrFun hsq 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have htr : (A 0 0 + A 1 1) ^ 2 = 4 := by linear_combination e00 + e11 + 2 * hdet
  have hne : A 0 0 + A 1 1 ≠ 0 := by
    intro h; rw [h] at htr; norm_num at htr
  have hb : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  have hc : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  rw [hb, hc] at e00 hdet
  have ea : A 0 0 * A 0 0 = 1 := by simpa using e00
  have hd' : A 0 0 * A 1 1 = 1 := by simpa using hdet
  have hda : A 1 1 = A 0 0 := by linear_combination (-(A 1 1)) * ea + A 0 0 * hd'
  have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination ea
  rcases mul_eq_zero.mp ha with h | h
  · left
    have h1 : A 0 0 = 1 := by linear_combination h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hda, h1]
  · right
    have h1 : A 0 0 = -1 := by linear_combination h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hda, h1]
