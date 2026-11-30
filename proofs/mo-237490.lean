import OMAStatements.S_mo_237490
import Mathlib

open OMA.S_mo_237490 Matrix Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, 1]
  let d : Fin 2 → ℝ := ![2, 3]
  have hd : ∀ j, 1 < d j := by intro j; fin_cases j <;> norm_num [d]
  have hu : U * U.conjTranspose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hv : V * V.conjTranspose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hc : U.charpoly = V.charpoly := by
    simp [Matrix.charpoly_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, U, V, add_comm]
  have h' := h 2 d hd U V hu hv hc
  have he : (weighted d U).det = (weighted d V).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, h']
  have him := congrArg Complex.im he
  norm_num [weighted, Matrix.det_fin_two, d, U, V, Complex.mul_im, Complex.mul_re] at him
