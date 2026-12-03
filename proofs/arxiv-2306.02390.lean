import OMAStatements.S_arxiv_2306_02390

namespace OMA.P2306

open OMA.S_arxiv_2306_02390

theorem hJ (F : Type) [Field F] : J F * J F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, J]

set_option maxHeartbeats 4000000 in
theorem hX (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar] <;>
    field_simp

set_option maxHeartbeats 4000000 in
theorem hY2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F * ybar F = !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1/2, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem hY (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_three, hY2 F h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem hXJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar, J] <;>
    field_simp

set_option maxHeartbeats 4000000 in
theorem hYJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar, J] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem htr (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, xbar, ybar]
  field_simp

end OMA.P2306

open OMA.S_arxiv_2306_02390 OMA.P2306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  have hdet : (ybar F).det = 1 := by
    have d3 : (ybar F).det ^ 3 = 1 := by rw [← Matrix.det_pow, hY F h2, Matrix.det_one]
    have dJ : (J F).det ≠ 0 := by
      intro h
      have := congrArg Matrix.det (hJ F)
      rw [Matrix.det_mul, h, Matrix.det_one] at this
      simp at this
    have d2 : (ybar F).det ^ 2 = 1 := by
      have := congrArg Matrix.det (hYJ F h2)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
      have : ((ybar F).det ^ 2 - 1) * (J F).det = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h dJ
    have : (ybar F).det = (ybar F).det ^ 3 - (ybar F).det * ((ybar F).det ^ 2 - 1) := by ring
    rw [this, d3, d2]; ring
  exact ⟨hX F h2 a ha, hY F h2, hdet, hXJ F h2 a ha, hYJ F h2, htr F h2 a ha⟩
