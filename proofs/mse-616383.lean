import OMAStatements.S_mse_616383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_616383.main := by
  intro a h
  first
    | exact h.of_abs.tendsto_atTop_zero
    | exact (tendsto_zero_iff_abs_tendsto_zero a).mpr h.tendsto_atTop_zero
