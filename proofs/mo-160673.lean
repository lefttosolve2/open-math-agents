import OMAStatements.S_mo_160673
import Mathlib

open OMA.S_mo_160673
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_160673.main := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
  let betaStar : Fin 1 → ℝ := fun _ => 1
  let w : Fin 1 → ℝ := fun _ => 0
  let betaHat : Fin 1 → ℝ := fun _ => 0
  let zhat : Fin 1 → ℝ := fun _ => 1
  let S : Finset (Fin 1) := Finset.univ
  refine ⟨1, 1, X, betaStar, w, 1, S, betaHat, zhat, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    simp [S, betaStar]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rfl
    · intro b hb
      norm_num [lassoObj, X, betaStar, w, betaHat, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      nlinarith [le_abs_self (b 0), sq_nonneg (b 0)]
    · intro i hi
      simp [SubgradAbs, betaHat, zhat]
    · intro j
      norm_num [X, betaHat, zhat, w, betaStar, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      change -(1 : ℝ) + 1 = 0
      norm_num
    · intro j hj
      exact (hj (Finset.mem_univ j)).elim
    · intro i hi
      simp [betaStar, zhat]
  · refine ⟨0, ?_⟩
    simp [betaHat, betaStar]
