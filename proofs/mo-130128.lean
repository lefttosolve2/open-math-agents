import OMAStatements.S_mo_130128
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_130128.main := by
  refine ⟨!![1, 2/5, 2/5; 2/5, 1, -2/5; 2/5, -2/5, 1], ?_, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        by_contra h
        apply hx
        have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        ext i; fin_cases i <;> simp [h0, h1, h2]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 - x 2)]
  · intro i; fin_cases i <;> simp
  · rintro ⟨r, hr, M, d, hA⟩
    have e01 := congrFun (congrFun hA 0) 1
    have e02 := congrFun (congrFun hA 0) 2
    have e12 := congrFun (congrFun hA 1) 2
    interval_cases r
    · simp [Matrix.mul_apply, Matrix.diagonal] at e01
    · simp [Matrix.mul_apply, Matrix.diagonal] at e01 e02 e12
      have : (M 0 0 * M 1 0) * (M 0 0 * M 2 0) * (M 1 0 * M 2 0) =
          (M 0 0 * M 1 0 * M 2 0) ^ 2 := by ring
      rw [← e01, ← e02, ← e12] at this
      nlinarith [sq_nonneg (M 0 0 * M 1 0 * M 2 0)]
