import OMAStatements.S_mse_1228714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1228714.main := by
  intro u h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => simp [h1]
  | succ m hm ih =>
    rw [hrec m hm, ih, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    have hp : 0 < 2 ^ (m - 1) := by positivity
    omega
