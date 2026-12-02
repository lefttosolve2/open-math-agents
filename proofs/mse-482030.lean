import OMAStatements.S_mse_482030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482030.main := by
  intro d n h
  have he : Even (n ^ 2) := ⟨d ^ 2, by linarith⟩
  have hn : Even n := (Int.even_pow.mp he).1
  exact even_iff_two_dvd.mp hn
