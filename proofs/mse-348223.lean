import OMAStatements.S_mse_348223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_348223.main := by
  intro f g a hf hg h
  first
    | exact hf.eventually_lt hg h
    | exact Filter.Tendsto.eventually_lt hf hg h
