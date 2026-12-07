import OMAStatements.S_mo_346962
import Mathlib

/-!
# Real rotation matrix is not similar to a symmetric matrix (MathOverflow 346962)

Since `T ^ 2 = -1`, any `S = Q * T * P` with `P * Q = 1` satisfies `S * S = -1`.
Looking at the `(0, 0)` entry of `S * S` when `S.transpose = S` yields
`(S 0 0) ^ 2 + (S 0 1) ^ 2 = -1`, contradicting nonnegativity of squares in `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hSym hS
  have hT2 : OMA.S_mo_346962.T * OMA.S_mo_346962.T = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_346962.T]
  have hS2 : S * S = -1 := by
    calc S * S = (Q * OMA.S_mo_346962.T * P) * (Q * OMA.S_mo_346962.T * P) := by rw [hS]
      _ = Q * (OMA.S_mo_346962.T * (P * Q) * OMA.S_mo_346962.T) * P := by
          simp only [Matrix.mul_assoc]
      _ = Q * (-1) * P := by rw [hPQ, Matrix.mul_one, hT2]
      _ = -(Q * P) := by simp
      _ = -1 := by rw [hQP]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hS2
  have hsym10 : S 1 0 = S 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hSym
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hsym10, Matrix.neg_apply,
    Matrix.one_apply_eq] at h00
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
