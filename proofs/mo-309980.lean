import OMAStatements.S_mo_309980
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro equiv
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 3; 4, 0, 0; 3, 1, 0]
  have hNonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hDiag : ∀ i, A i i = 0 := by
    intro i
    fin_cases i <;> norm_num [A]
  have hDet : A.det ≠ 0 := by norm_num [A, Matrix.det_fin_three, Matrix.cons_val_two]
  have hx : A *ᵥ (fun _ => 1 / 4) = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have h := (equiv 3 A hNonneg hDiag hDet).mp ⟨_, fun _ => by norm_num, hx⟩
  apply h
  refine ⟨![-1, 3, -1], by norm_num [Fin.sum_univ_three, Matrix.cons_val_two], ?_⟩
  intro i
  fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
