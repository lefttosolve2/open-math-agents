import OMAStatements.S_mo_341720
import Mathlib

open OMA.S_mo_341720

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, E, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> simp [F, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> simp [H, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    simp [E, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, J, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, J, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  · intro z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [q, v, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_zero, mul_one, norm_zero]
    have h2 : 0 < ‖z‖ ^ 2 := pow_pos hpos 2
    norm_num
    exact h2
  · simp [q, v]
  · simp [q, E, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [J, Matrix.det_fin_two_of]
