import OMAStatements.S_mo_86981
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro C
    rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    have hd : (U.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) U.det :=
      ((Int.castRingHom ℝ).map_det U).symm
    rw [Matrix.det_mul, abs_mul, hd] 
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
