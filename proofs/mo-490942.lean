import OMAStatements.S_mo_490942
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact lintegral_lintegral_swap hf
