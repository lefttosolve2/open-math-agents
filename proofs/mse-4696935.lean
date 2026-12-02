import OMAStatements.S_mse_4696935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4696935.main := by
  intro n h
  rcases Int.even_or_odd n with he | ho
  · exfalso
    have h3 : Even (n ^ 3) := Int.even_pow.mpr ⟨he, by norm_num⟩
    have h5 : Even (5 : ℤ) := (Int.even_add.mp h).mp h3
    exact absurd h5 (by decide)
  · exact ho
