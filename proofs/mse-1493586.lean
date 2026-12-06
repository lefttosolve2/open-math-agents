import OMAStatements.S_mse_1493586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1493586.main := by
  intro a b L k l ha hb
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  have e : (fun n => b (n + k)) = fun n => a (n + l) := funext hb
  rw [e]
  exact (Filter.tendsto_add_atTop_iff_nat l).mpr ha
