import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

set_option maxHeartbeats 4000000 in
theorem oma_hx2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a * xbar F a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | (left; field_simp; ring1)
      | (left; field_simp; done)
      | (left; ring1)
      | (field_simp; ring1)
      | (field_simp; done)
      | ring1

set_option maxHeartbeats 4000000 in
theorem oma_hJJ (F : Type) [Field F] : J F * J F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
theorem oma_hy3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F * ybar F * ybar F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | (left; field_simp; ring1)
      | (left; field_simp; done)
      | (left; ring1)
      | (field_simp; ring1)
      | (field_simp; done)
      | ring1

set_option maxHeartbeats 4000000 in
theorem oma_hxJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | (left; field_simp; ring1)
      | (left; field_simp; done)
      | (left; ring1)
      | (field_simp; ring1)
      | (field_simp; done)
      | ring1

set_option maxHeartbeats 4000000 in
theorem oma_hyJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | (left; field_simp; ring1)
      | (left; field_simp; done)
      | (left; ring1)
      | (field_simp; ring1)
      | (field_simp; done)
      | ring1

theorem oma_htr (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [xbar, ybar, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | (field_simp; ring1)
      | (field_simp; done)
      | ring1

theorem oma_hdet (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  have h3 : (ybar F).det * (ybar F).det * (ybar F).det = 1 := by
    have := congrArg Matrix.det (oma_hy3 F h2)
    simpa [Matrix.det_mul] using this
  have hJ : (J F).det * (J F).det = 1 := by
    have := congrArg Matrix.det (oma_hJJ F)
    simpa [Matrix.det_mul] using this
  have hJ0 : (J F).det ≠ 0 := by
    intro h
    rw [h] at hJ
    simp at hJ
  have h2' : (ybar F).det * (J F).det * (ybar F).det = (J F).det := by
    have := congrArg Matrix.det (oma_hyJ F h2)
    simpa [Matrix.det_mul, Matrix.det_transpose] using this
  have h4 : (ybar F).det * (ybar F).det = 1 := by
    apply mul_right_cancel₀ hJ0
    linear_combination h2'
  rw [h4, one_mul] at h3
  exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  refine ⟨?_, ?_, oma_hdet F h2, oma_hxJ F h2 a ha, oma_hyJ F h2, oma_htr F h2 a ha⟩
  · rw [pow_two]
    exact oma_hx2 F h2 a ha
  · rw [pow_succ, pow_two]
    exact oma_hy3 F h2
