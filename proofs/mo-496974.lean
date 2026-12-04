import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h10
  -- the trace is nonzero: otherwise a * (a + d) = 2 forces 2 = 0
  have hs : A 0 0 + A 1 1 ≠ 0 := by
    intro hs
    have h2 : (2 : ℂ) = 0 := by linear_combination (-1) * h00 - hdet + A 0 0 * hs
    norm_num at h2
  have hb : A 0 1 = 0 := by
    have h' : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h''
    · exact absurd h'' hs
  have hc : A 1 0 = 0 := by
    have h' : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h''
    · exact absurd h'' hs
  rw [hb, hc] at h00 hdet
  have haa : A 0 0 * A 0 0 = 1 := by linear_combination h00
  have had : A 0 0 * A 1 1 = 1 := by linear_combination hdet
  have hda : A 1 1 = A 0 0 := by linear_combination (-(A 1 1)) * haa + A 0 0 * had
  have hcases : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination haa
  rcases mul_eq_zero.mp hcases with h1 | h1
  · left
    have ha : A 0 0 = 1 := by linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]
  · right
    have ha : A 0 0 = -1 := by linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]
