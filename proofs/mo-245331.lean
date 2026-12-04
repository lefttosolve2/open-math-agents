import OMAStatements.S_mo_245331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  have hs : star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hS : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) + 1 = !![2, 0; 0, 1] := by
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hR : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1/2, 0; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) + 1) := by
    rw [hS, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  have h1 := h _ hunit
  rw [Matrix.fromBlocks_multiply] at h1
  have h2 := (Matrix.fromBlocks_inj.mp h1).2.2.2
  rw [hS, hR, hs] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [Matrix.add_apply] at h3
