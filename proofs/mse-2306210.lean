import OMAStatements.S_mse_2306210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2306210.main := by
  intro a h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ m hm ih => rw [hrec m hm, ih]; norm_num
