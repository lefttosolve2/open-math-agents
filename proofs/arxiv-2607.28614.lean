import OMAStatements.S_arxiv_2607_28614
import Mathlib

open OMA.S_arxiv_2607_28614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  obtain ⟨hp0, hp1⟩ := hp
  have hts : t + s ≠ 0 := by positivity
  have hD : t + s - (2 * p - 1) * t ≠ 0 := by nlinarith
  have key : ∀ y : Fin 2 → ℝ, Matrix.mulVec (driftMatrix p t s) y + driftOffset l t s = 0 ↔
      (((2 * p - 1) * t - (t + s)) * y 0 + (2 * l - 1) * t * s = 0 ∧
       (2 * p - 1) * s * y 0 - (t + s) * y 1 + (2 * l - 1) * s ^ 2 = 0) := by
    intro y
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      constructor
      · field_simp at h0; linear_combination h0
      · field_simp at h1; linear_combination h1
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp; linear_combination h0
      · simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp; linear_combination h1
  rw [key]
  constructor
  · rintro ⟨h0, h1⟩
    have e0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]; linear_combination -h0
    have e1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      apply mul_left_cancel₀ hts
      rw [e0] at h1
      field_simp at h1
      linear_combination -h1
    funext i
    fin_cases i
    · simpa using e0
    · simpa using e1
  · rintro rfl
    simp
    constructor
    · field_simp; ring
    · field_simp; ring
