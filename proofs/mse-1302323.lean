import OMAStatements.S_mse_1302323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1302323.main := by
  intro x h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ m hm ih =>
    rw [hrec m hm, lt_div_iff₀ (by linarith)]
    nlinarith
