import OMAStatements.S_mse_2295231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2295231.main := by
  intro A h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add]
  intro heq
  nlinarith [sq_nonneg (A 0 1 - A 1 0), sq_nonneg (1 + A 0 0 + A 1 1)]
