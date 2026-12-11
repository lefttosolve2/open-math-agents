import OMAStatements.S_mse_1643782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1643782.main := by
  intro a b c h hb
  exact Nat.Coprime.coprime_dvd_right hb h
