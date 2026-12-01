import OMAStatements.S_mo_284251
import Mathlib

/-!
Integer matrices P and Q with explicit inverses (so their determinants are units) satisfy
P * T * Q = diagonal (1, 1, 1, 1, 0) for the truncation T; multiplying by invertible matrices
keeps the rank, and the diagonal matrix has rank 4.
-/

namespace OMA.Q284251

def T : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 1, 0, 0, 0;
     1, 2, 1, 0, 0;
     0, 1, 0, 1, 0;
     0, 1, 1, 1, 1;
     0, 0, 1, 0, 1]

def P : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     -1, 1, 0, 0, 0;
     -1, 1, -1, 0, 0;
     1, -1, 0, 1, 0;
     0, 0, 1, -1, 1]

def Pi : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     1, 1, 0, 0, 0;
     0, 1, -1, 0, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 1, 1]

def Q : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, -1, 1, 1, -1;
     0, 1, -1, -1, 1;
     0, 0, 1, 1, -1;
     0, 0, 0, 1, -1;
     0, 0, 0, 0, 1]

def Qi : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, -1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

def d : Fin 5 → ℚ := ![1, 1, 1, 1, 0]

theorem hT : OMA.S_mo_284251.A.submatrix Fin.succ Fin.castSucc = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hD : P * T * Q = Matrix.diagonal d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, T, Q, d, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num

theorem hP : Pi * P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Pi, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem hQ : Qi * Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q, Qi, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

end OMA.Q284251

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  rw [OMA.Q284251.hT]
  have uP := Matrix.isUnit_det_of_left_inverse OMA.Q284251.hP
  have uQ := Matrix.isUnit_det_of_left_inverse OMA.Q284251.hQ
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det OMA.Q284251.P OMA.Q284251.T uP,
    ← Matrix.rank_mul_eq_left_of_isUnit_det OMA.Q284251.Q (OMA.Q284251.P * OMA.Q284251.T) uQ,
    OMA.Q284251.hD, Matrix.rank_diagonal]
  decide
