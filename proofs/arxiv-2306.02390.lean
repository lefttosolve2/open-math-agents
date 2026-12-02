import OMAStatements.S_arxiv_2306_02390

namespace OMA.Sol230602390
open OMA.S_arxiv_2306_02390

def Y2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

theorem y2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F * ybar F = Y2 F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem y3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : Y2 F * ybar F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> field_simp <;> ring

theorem jj (F : Type) [Field F] : J F * J F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem xx (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a * xbar F a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> field_simp

def JX (F : Type) [Field F] (a : F) : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, a / 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2 / a]

def JY (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, -1 / 2, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -2, 1, 0, -2]

theorem jx (F : Type) [Field F] (a : F) : J F * xbar F a = JX F a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, xbar, JX, Matrix.mul_apply, Fin.sum_univ_succ]

theorem jy (F : Type) [Field F] : J F * ybar F = JY F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, ybar, JY, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xJx (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  rw [Matrix.mul_assoc, jx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, J, JX, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

theorem yJy (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  rw [Matrix.mul_assoc, jy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, J, JY, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

theorem tr (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, xbar, ybar, Fin.sum_univ_succ]
  field_simp

end OMA.Sol230602390

open OMA.S_arxiv_2306_02390 OMA.Sol230602390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  have hy3 : ybar F ^ 3 = 1 := by
    rw [pow_succ, pow_two, y2 F h2, y3 F h2]
  have hdJ : (J F).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det (jj F)
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hd2 : (ybar F).det * (ybar F).det = 1 := by
    have := congrArg Matrix.det (yJy F h2)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    apply mul_right_cancel₀ hdJ
    linear_combination this
  have hd3 : (ybar F).det ^ 3 = 1 := by
    rw [← Matrix.det_pow, hy3, Matrix.det_one]
  refine ⟨by rw [pow_two]; exact xx F h2 a ha, hy3, ?_, xJx F h2 a ha, yJy F h2, tr F h2 a ha⟩
  linear_combination hd3 - (ybar F).det * hd2
