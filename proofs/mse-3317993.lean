import OMAStatements.S_mse_3317993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3317993.main := by
  intro n p
  constructor
  · intro h
    have h1 : n ≤ p := by nlinarith
    have h2 : p < n + 1 := by nlinarith
    have h3 : p = n := by omega
    subst h3
    have h4 : p = 0 := by nlinarith
    omega
  · rintro ⟨rfl, rfl⟩
    norm_num
