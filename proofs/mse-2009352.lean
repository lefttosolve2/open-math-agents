import OMAStatements.S_mse_2009352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2009352.main := by
  intro f hf h
  have ht : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds (f 0)) := (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => h x hx)
