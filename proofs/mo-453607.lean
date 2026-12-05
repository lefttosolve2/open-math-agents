import OMAStatements.S_mo_453607
import Mathlib

open OMA.S_mo_453607

private lemma rays_det (i : ℤ) : (rays i).det = -1 := by
  simp [rays, Matrix.det_fin_two]

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  refine ⟨rays_det i, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  simp [rays_det]
