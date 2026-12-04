import OMAStatements.S_mo_307230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F h v hv
  rw [← h v hv]
  have h0 := Submodule.starProjection_inner_eq_zero (K := K) u v hv
  rw [inner_sub_left] at h0
  linarith
