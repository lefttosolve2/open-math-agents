import OMAStatements.S_mse_1672990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1672990.main := by
  intro x p hp h
  by_contra hle
  push_neg at hle
  have h1 : p ∣ x.factorial := Nat.dvd_factorial hp.pos hle
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
