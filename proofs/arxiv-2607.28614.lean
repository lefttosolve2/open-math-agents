import OMAStatements.S_arxiv_2607_28614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hD : 0 < t + s - (2 * p - 1) * t := by nlinarith [hp.2]
  have hts : 0 < t + s := by linarith
  have hD' := hD.ne'
  have hts' := hts.ne'
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have e0' : ((2 * p - 1) * t - (t + s)) * x 0 + (2 * l - 1) * t * s = 0 := by
      field_simp at e0; linear_combination e0
    have e1' : (2 * p - 1) * s * x 0 - (t + s) * x 1 + (2 * l - 1) * s ^ 2 = 0 := by
      field_simp at e1; linear_combination e1
    have hx0' : x 0 * (t + s - (2 * p - 1) * t) = (2 * l - 1) * t * s := by
      linear_combination -e0'
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD']; exact hx0'
    have hx1' : (t + s) * (x 1 * (t + s - (2 * p - 1) * t) - (2 * l - 1) * s ^ 2) = 0 := by
      linear_combination (-(t + s - (2 * p - 1) * t)) * e1' + (2 * p - 1) * s * hx0'
    have hx1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD']
      rcases mul_eq_zero.mp hx1' with h | h
      · exact absurd h hts'
      · linear_combination h
    ext i; fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl
    generalize hDdef : t + s - (2 * p - 1) * t = D at hD' ⊢
    ext i; fin_cases i
    · simp [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      rw [← hDdef]
      ring
    · simp [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      rw [← hDdef]
      ring
