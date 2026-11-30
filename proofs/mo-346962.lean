import OMAStatements.S_mo_346962
import Mathlib

open OMA.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hSym hS
  have hTT : T * T = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hS2 : S * S = -1 := by
    rw [hS]
    calc Q * T * P * (Q * T * P) = Q * T * (P * Q) * T * P := by simp only [Matrix.mul_assoc]
      _ = Q * (T * T) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hTT]; simp [hQP]
  have hsym : ∀ i j, S j i = S i j := by
    intro i j
    have := congrFun (congrFun hSym i) j
    simpa [Matrix.transpose_apply] using this
  have h00 := congrFun (congrFun hS2 0) 0
  have h11 := congrFun (congrFun hS2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hsym 1 0] at h00 h11
  simp at h00 h11
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1), sq_nonneg (S 1 1)]
