import OMAStatements.S_mo_346962
import Mathlib

open OMA.S_mo_346962 in
theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS hSQ
  have hdet : S.det = 1 := by
    rw [hSQ, Matrix.det_mul, Matrix.det_mul]
    have h1 : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
    have hT : T.det = 1 := by simp [T, Matrix.det_fin_two]
    rw [hT]
    linear_combination h1
  have htr : S.trace = 0 := by
    rw [hSQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    simp [T, Matrix.trace_fin_two]
  have h01 : S 0 1 = S 1 0 := by
    have := congrFun (congrFun hS 1) 0
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  rw [h01] at hdet
  have : S 1 1 = - S 0 0 := by linarith
  rw [this] at hdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 1 0)]
