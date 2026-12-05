import OMAStatements.S_mo_453607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by

  intro i
  have hd : (OMA.S_mo_453607.rays i).det = -1 := by
    unfold OMA.S_mo_453607.rays
    rw [Matrix.det_fin_two_of]
    ring
  refine ⟨hd, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hd]
  exact isUnit_one.neg
