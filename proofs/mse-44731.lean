import OMAStatements.S_mse_44731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_44731.main := by
  intro x h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ n hn ih =>
    rw [hrec n hn]
    linarith
