import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

namespace OMA.P_arxiv_2306_02390

variable {F : Type} [Field F]

/-- The square of ȳ. -/
def y2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

theorem t1 (a : F) (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) : xbar F a * xbar F a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

theorem t2a (h2 : (2 : F) ≠ 0) : ybar F * ybar F = y2 F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem t2b (h2 : (2 : F) ≠ 0) : y2 F * ybar F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

set_option maxHeartbeats 2000000 in
theorem t3 (a : F) (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

set_option maxHeartbeats 2000000 in
theorem t4 (h2 : (2 : F) ≠ 0) : (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem t5 (a : F) (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [xbar, ybar, Matrix.trace, Fin.sum_univ_succ]
  field_simp

theorem y_cube (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_succ, pow_two, t2a h2, t2b h2]

theorem det_y (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  have h3 : (ybar F).det ^ 3 = 1 := by
    rw [← Matrix.det_pow, y_cube h2, Matrix.det_one]
  have hJ : (J F).det * (J F).det = 1 := by
    have hJJ : J F * J F = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [← Matrix.det_mul, hJJ, Matrix.det_one]
  have hJ0 : (J F).det ≠ 0 := by
    intro h
    rw [h] at hJ
    simp at hJ
  have h4 := congrArg Matrix.det (t4 h2)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h4
  have h5 : (ybar F).det ^ 2 = 1 := by
    have : (J F).det * ((ybar F).det ^ 2 - 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hJ0
    · linear_combination h
  calc (ybar F).det = (ybar F).det ^ 3 - (ybar F).det * ((ybar F).det ^ 2 - 1) := by ring
    _ = 1 := by rw [h3, h5]; ring

end OMA.P_arxiv_2306_02390

open OMA.P_arxiv_2306_02390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  refine ⟨?_, y_cube h2, det_y h2, t3 a h2 ha, t4 h2, t5 a h2 ha⟩
  rw [pow_two]
  exact t1 a h2 ha
