import OMAStatements.S_mo_307230
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_307230


theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F hF v hv
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr hv]
  exact hF v hv
