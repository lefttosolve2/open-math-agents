import OMAStatements.S_mo_309114
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_309114.main := by
  intro all
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hAt : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.transpose_apply]
  have hBt : Bᵀ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.transpose_apply]
  have hAp : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    intro v
    simp only [dotProduct, mulVec, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [A]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hBp : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v) := by
    intro v
    simp [dotProduct, mulVec, Fin.sum_univ_succ, B]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hABp : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((A * B) *ᵥ v) := by
    intro v
    simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_succ, A, B]
    nlinarith [sq_nonneg (2 * v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hABn : (A * B)ᵀ ≠ A * B := by
    intro heq
    have he : (A * B)ᵀ (0 : Fin 2) 1 = (A * B) (0 : Fin 2) 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    norm_num [A, B, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ] at he
  exact hABn ((all 2 A B hAt hAp hBt hBp).mp hABp)
