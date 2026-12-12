import OMAStatements.S_mo_491348
import Mathlib

-- Proof of mo-491348
-- Credit: @shingokmg
-- Method: Mathlib's `CategoryTheory.mono_iff_isIso_fst` applied to the limit cone of
-- `pullback f f` (`pullbackIsPullback f f`).

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_491348.main := by
  intro C _ _ X Y f
  exact mono_iff_isIso_fst (c := PullbackCone.mk (pullback.fst f f) (pullback.snd f f) pullback.condition) (pullbackIsPullback f f)
