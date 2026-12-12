import OMAStatements.S_mo_346962

/-!
# mo-346962: the rotation `[[0,-1],[1,0]]` is not similar to a symmetric matrix

A similar matrix `S = Q T P` (with `P Q = Q P = 1`) has `tr S = tr T = 0` (`trace_mul_cycle`) and
`det S = det T = 1`. A symmetric `2 × 2` matrix `[[a, b], [b, -a]]` has `det = -a² - b² ≤ 0`.
-/

-- Problem: MathOverflow 346962 (symmetrizing banded matrices by similarity)
-- Credit: @SulkBash

open OMA.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS hSdef
  have htr : S.trace = 0 := by
    rw [hSdef, Matrix.trace_mul_cycle, hPQ, one_mul]
    simp [T, Matrix.trace_fin_two]
  have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hT : T.det = 1 := by simp [T, Matrix.det_fin_two]
  have hdet : S.det = 1 := by
    rw [hSdef, Matrix.det_mul, Matrix.det_mul]
    calc Q.det * T.det * P.det = T.det * (P.det * Q.det) := by ring
      _ = 1 := by rw [hT, h1, one_mul]
  have h01 : S 0 1 = S 1 0 := by
    have := congrFun (congrFun hS 1) 0
    rwa [Matrix.transpose_apply] at this
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, h01] at hdet
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [h11] at hdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 1 0)]
