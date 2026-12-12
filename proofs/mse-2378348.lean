import OMAStatements.S_mse_2378348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2378348.main := by
  intro n B x h hx hB
  have hd : (B ^ 2).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, h⟩
  rw [Matrix.det_pow] at hd
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  exact hdet.ne_zero ((pow_eq_zero_iff two_ne_zero).mp hd)
