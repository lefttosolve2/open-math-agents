import OMAStatements.S_mo_259430
import Mathlib

-- Credit: @Oceanswave

/-!
# Lebesgue density theorem on `ℝ` (MO 259430)

Direct proof using Besicovitch covering on the finite-dimensional real normed
space `ℝ`, applied to Lebesgue measure `MeasureTheory.volume`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_259430.main := fun s =>
  Besicovitch.ae_tendsto_measure_inter_div (MeasureTheory.volume : MeasureTheory.Measure ℝ) s
