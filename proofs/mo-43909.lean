import OMAStatements.S_mo_43909
import Mathlib

-- Proof of mo-43909
-- Credit: @shingokmg
-- Method: this is Mathlib's `CategoryTheory.Limits.mono_iff_isPullback`.

theorem OMA.solution : type_of% @OMA.S_mo_43909.main :=
  fun _ _ _ _ f => CategoryTheory.mono_iff_isPullback f
