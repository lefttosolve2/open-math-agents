import OMAStatements.S_mo_457497
import Mathlib

/-!
Everything is finite: there are only 16 codes of length two, so both parts are checked by
kernel evaluation after unfolding the definitions. The witness is the code
`{00, 10}`, whose two words are at distance one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  refine ⟨by decide +kernel, {![false, false], ![true, false]}, by decide +kernel⟩
