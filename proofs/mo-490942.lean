import OMAStatements.S_mo_490942
import Mathlib

-- Tonelli's theorem: MeasureTheory.lintegral_lintegral_swap.

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact MeasureTheory.lintegral_lintegral_swap hf
