import OMAStatements.S_mo_311744
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A counterexample to the diagonal scaling proposed in MathOverflow question311744.
The matrix has three distinct positive eigenvalues, 1, 2, and 3, and the
symmetric part already has the prescribed block form with r = 1.
For every positive first diagonal coefficient, the proposed symmetrized
product fails to be positive semidefinite.

Source: https://mathoverflow.net/questions/311744/on-a-matrix-inequality-based-on-the-schur-horn-theorem
-/

namespace OMA.S_mo_311744

private def counterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  !![6, 1, 1; -1, 0, 1; -8, -2, 0]

private lemma counterexample_positive : PositiveDiagonalizable counterexample := by
  refine ⟨!![-1, -3, -1; 3, 5, 1; 2, 7, 2], ![1, 2, 3], ?_, ?_, ?_⟩
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two]
  · intro i
    fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [counterexample, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

private lemma counterexample_block : BlockForm 1 counterexample := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [counterexample] at *
  · intro i hi
    fin_cases i <;> norm_num [counterexample] at *
  · intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> norm_num at *

private lemma counterexample_no_scaling (d : Fin 3 → ℝ) (hd : 0 < d 0) :
    ¬ (counterexample * Matrix.diagonal d +
      (counterexample * Matrix.diagonal d).transpose).PosSemidef := by
  intro h
  have hpos := h.dotProduct_mulVec_nonneg ![0, 1, 1]
  have hneg := h.dotProduct_mulVec_nonneg ![0, 1, -1]
  simp [counterexample, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.transpose_apply] at hpos hneg
  have h₂ : d 2 = 2 * d 1 := by linarith
  have htest := h.dotProduct_mulVec_nonneg ![d 1 - d 0, -6 * d 0 - 1, 0]
  simp [counterexample, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.transpose_apply] at htest
  have h₁ : d 1 = d 0 := by nlinarith [sq_nonneg (d 1 - d 0)]
  have hlast := h.dotProduct_mulVec_nonneg ![1, 0, d 0 + 1]
  simp [counterexample, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.transpose_apply, h₂, h₁] at hlast
  nlinarith [sq_pos_of_pos hd]

end OMA.S_mo_311744

open OMA.S_mo_311744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311744.main) := by
  intro h
  obtain ⟨δ, d, hδ, hd, _, hpsd⟩ :=
    h 3 1 (by decide) (by decide) counterexample counterexample_positive counterexample_block
  apply counterexample_no_scaling d (by simpa only [hd 0 (by decide)] using hδ)
  exact hpsd
