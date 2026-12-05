import OMAStatements.S_mo_341720
import Mathlib

open OMA.S_mo_341720

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  dsimp [OMA.S_mo_341720.comm, E, F, H, OMA.S_mo_341720.J, v, q]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  · ext i <;> fin_cases i <;> norm_num
  · ext i <;> fin_cases i <;> norm_num
  · intro h
    have := congr_fun h 0
    norm_num at this
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro z hz
    norm_num
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  · norm_num
  · norm_num
  · norm_num [Matrix.det_fin_two]
