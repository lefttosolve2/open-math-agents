import OMAStatements.S_mo_311595
import Mathlib

open OMA.S_mo_311595

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 3 < 2 := by nlinarith
  have hp : 0 < Real.sqrt 3 + 2 := by linarith
  set x22 : ℝ := -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) with hx22
  have hx0 : 0 ≤ x22 := by
    rw [hx22, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hx1 : x22 ≤ 1 / 2 := by
    rw [hx22, neg_le, ← neg_div, ← sub_nonneg]
    have : 0 < 2 * (Real.sqrt 3 + 2) := by positivity
    rw [div_sub' (by positivity)]
    apply div_nonneg _ this.le
    nlinarith
  have htr : A.trace = -1 := by
    simp [A, Matrix.trace_fin_two]
  have hdet : A.det = 1 / 4 := by
    simp [A, Matrix.det_fin_two]
    nlinarith
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, htr, hdet]
    simp only [map_neg, map_one]
    rw [show (Polynomial.C (1 / 4 : ℝ)) = Polynomial.C (1 / 2) * Polynomial.C (1 / 2) by
      rw [← Polynomial.C_mul]; norm_num]
    have h2 : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]; norm_num
    linear_combination (-Polynomial.X) * h2
  · have : X = Matrix.diagonal ![1 / 2, x22] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, x22]
    rw [this, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hx0]
  · have : -(A * X + X * A.transpose) = Matrix.diagonal ![1, 0] := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [A, X] <;> field_simp <;> ring
    rw [this, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · have : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X = Matrix.diagonal ![0, 1 / 2 - x22] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, x22] <;> norm_num
    rw [this, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp <;> linarith
  · simp [A, X, Matrix.trace_fin_two]
    norm_num
