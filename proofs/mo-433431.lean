import OMAStatements.S_mo_433431
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => by simpa using h, fun x => ?_, ?_⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by simpa using hy⟩, fun ⟨y, hy⟩ => ⟨y, by simpa using hy⟩⟩
  · intro h
    have := @h 0 1 (by decide)
    exact absurd this (by decide)
