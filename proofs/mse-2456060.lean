import OMAStatements.S_mse_2456060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2456060.main := by
  intro D fn f hc hf x y
  apply tendsto_nhds_unique (hf x)
  have e : (fun n => fn n x) = (fun n => fn n y) := funext fun n => hc n x y
  rw [e]
  exact hf y
