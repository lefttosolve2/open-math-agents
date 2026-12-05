import OMAStatements.S_mo_245331
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hs : star a = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Matrix.star_apply]
  have haa' : a * star a = !![1, 0; 0, 0] := by
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  have haa : a * star a + 1 = !![2, 0; 0, 1] := by
    rw [haa']
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinv : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1 / 2, 0; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit (a * star a + 1) := by
    rw [haa, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have key := congrFun (congrFun (h a hu) (Sum.inl 0)) (Sum.inl 0)
  rw [haa, hinv, haa', hs] at key
  simp [Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two, a] at key
