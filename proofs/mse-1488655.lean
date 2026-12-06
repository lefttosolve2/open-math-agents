import OMAStatements.S_mse_1488655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1488655.main := by
  intro g hg hq
  have h : g = fun _ => 0 :=
    Rat.denseRange_cast.equalizer hg continuous_const (funext fun q => hq q)
  intro x
  rw [h]
