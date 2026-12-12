import OMAStatements.S_mse_2077319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2077319.main := by
  intro a b c ha hb hc h
  rcases le_total a b with h1 | h1
  · have h2 : c ≤ b := by nlinarith
    nlinarith
  · have h2 : b ≤ c := by nlinarith
    nlinarith
