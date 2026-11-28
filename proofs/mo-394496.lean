import OMAStatements.S_mo_394496
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A three-state counterexample to MathOverflow394496.
Use R₁=[[0,1,0],[0,0,1],[0,0,1]], μ₁=2, R₂=I and μ₂=1.
The first transition matrix is [[a,2a,1−3a],[0,a,1−a],[0,0,1]],
where a=exp(−2)>0, and the second transition matrix is I.
The diagonal row pairs have determinant a². The distinct row pairs
(0,0),(0,1),(2,2) have determinant2a², a strictly larger volume.

The matrix exponential is evaluated by an explicit rational similarity,
commuting diagonal and square-zero matrices, and the exponential series.
Source: https://mathoverflow.net/questions/394496/maximum-volume-submatrices-of-a-khatri-rao-product-of-matrix-exponentials
-/

open scoped Matrix.Norms.Operator

namespace OMA.S_mo_394496

private def R : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 1]

private def U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; 0, 0, 1]

private def V : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, 1, -1; 0, 0, 1]

private def D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-2, -2, 0]

private def N : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 0, 0, 0; 0, 0, 0]

private lemma UV : U * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ]

private lemma VU : V * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ]

private lemma U_isUnit : IsUnit U := ⟨⟨U, V, UV, VU⟩, rfl⟩

private lemma U_inv : U⁻¹ = V := Matrix.inv_eq_right_inv UV

private lemma similarity : (2 : ℝ) • (R - 1) = U * (D + N) * U⁻¹ := by
  rw [U_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R, U, V, D, N, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> decide

private lemma DN_commute : Commute D N := by
  change D * N = N * D
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, N, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ]

private lemma N_sq : N ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, pow_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ]

private lemma exp_N : NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ]
  · intro k hk
    have hk2 : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hk2 N_sq, smul_zero]

private noncomputable def a : ℝ := Real.exp (-2)

private lemma exp_D : NormedSpace.exp D = Matrix.diagonal ![a, a, 1] := by
  rw [D, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, ← Real.exp_eq_exp_ℝ]

private lemma exp_generator : NormedSpace.exp ((2 : ℝ) • (R - 1)) =
    !![a, 2 * a, 1 - 3 * a; 0, a, 1 - a; 0, 0, 1] := by
  rw [similarity, Matrix.exp_conj U (D + N) U_isUnit,
    Matrix.exp_add_of_commute _ _ DN_commute, exp_D, exp_N, U_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, V, N, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring


end OMA.S_mo_394496
namespace OMA.S_mo_394496

private lemma R_stochastic : RightStochastic R := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [R]
  · intro i
    fin_cases i <;> norm_num [R, Fin.sum_univ_succ]

private lemma identity_stochastic : RightStochastic (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Matrix.one_apply, Fin.sum_univ_succ]

private lemma transition_R : transition R 2 =
    !![a, 2 * a, 1 - 3 * a; 0, a, 1 - a; 0, 0, 1] := exp_generator

private lemma transition_identity : transition (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 1 := by
  simp [transition, NormedSpace.exp_zero]

private def alternativeRows : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (2, 2)]

private lemma alternative_injective : Function.Injective alternativeRows := by decide

private lemma diagonal_det :
    (selectedMatrix (transition R 2) (transition 1 1) (fun i => (i, i))).det = a ^ 2 := by
  rw [transition_R, transition_identity]
  norm_num [selectedMatrix, Matrix.det_fin_three, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

private lemma alternative_det :
    (selectedMatrix (transition R 2) (transition 1 1) alternativeRows).det = 2 * a ^ 2 := by
  rw [transition_R, transition_identity]
  norm_num [selectedMatrix, alternativeRows, Matrix.det_fin_three, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

end OMA.S_mo_394496

open OMA.S_mo_394496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394496.main) := by
  intro h
  have hd := h 3 (by decide) R 1 2 1 R_stochastic identity_stochastic
    (by norm_num) (by norm_num) alternativeRows alternative_injective
  rw [alternative_det, diagonal_det] at hd
  have ha : 0 < a := Real.exp_pos _
  rw [abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos ha)), abs_of_pos (sq_pos_of_pos ha)] at hd
  nlinarith [sq_pos_of_pos ha]
