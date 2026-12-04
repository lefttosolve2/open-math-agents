import OMAStatements.S_mo_221884
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  have : 0 < x^2 + y^2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
  nlinarith
