import OMAStatements.S_mo_311744
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The eigenvalues of the integer matrix are 1, 2, and 3. The vector
`(-1, 12, 0)` detects failure for every allowed diagonal scaling. -/

open Matrix OMA.S_mo_311744

private def A : Matrix (Fin 3) (Fin 3) ℝ := !![6,1,2; 1,0,-1; -6,0,0]
private def P : Matrix (Fin 3) (Fin 3) ℝ := !![1,2,3; 7,4,3; -6,-6,-6]
private def eig : Fin 3 → ℝ := ![1,2,3]

private theorem positive_diagonalization : PositiveDiagonalizable A := by
  refine ⟨P, eig, ?_, ?_, ?_⟩
  · norm_num [P, Matrix.det_fin_three, Matrix.cons_val_two]
  · intro i
    fin_cases i <;> norm_num [eig]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, A, P, eig, Matrix.diagonal]

private theorem block_form : BlockForm 1 A := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [A] at *
  · intro i hi
    fin_cases i <;> norm_num [A] at *
  · intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> norm_num [A] at *

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311744.main) := by
  intro h
  obtain ⟨δ, d, hδ, hleft, hright, hpos⟩ :=
    h 3 1 (by decide) (by decide) A positive_diagonalization block_form
  have h₀ := hleft 0 (by decide)
  have h₁ := hright 1 (by decide)
  have hq := hpos.dotProduct_mulVec_nonneg (![-1,12,0] : Fin 3 → ℝ)
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_diagonal] at hq
  norm_num [A, Fin.sum_univ_succ] at hq
  linarith
