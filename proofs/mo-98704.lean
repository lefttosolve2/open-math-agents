import OMAStatements.S_mo_98704
import Mathlib

open OMA.S_mo_98704

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
  refine ⟨U, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U]
  · intro h
    have hU2 : U * U = !![1, 0; 0, -1] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [U]
    have h01 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (0, 1) (0, 1)) h
    rw [hU2, Matrix.mul_apply, Fintype.sum_prod_type] at h01
    simp [averaged, U, Fin.sum_univ_two] at h01
