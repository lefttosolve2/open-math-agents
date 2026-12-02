import OMAStatements.S_mse_1141727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141727.main := by
  intro x hneg h
  have h' : Filter.Tendsto x Filter.atTop (nhdsWithin 0 (Set.Iio 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h, Filter.Eventually.of_forall hneg⟩
  have h2 := tendsto_inv_nhdsLT_zero.comp h'
  simpa [Function.comp_def, one_div] using h2
