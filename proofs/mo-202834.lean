import OMAStatements.S_mo_202834
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  have e : (w-z)*σ (w-z) = (z-w)*σ (z-w) := by
    rw [map_sub, map_sub]; ring
  rw [e, mul_comm (w - σ w)]
