import OMAStatements.S_mse_393695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_393695.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 8 * n ≤ n ^ 2 := by nlinarith
    have h2 : 8 * n ^ 2 ≤ n ^ 3 := by nlinarith
    have h3 : 8 * n ^ 3 ≤ n ^ 4 := by nlinarith
    have h5 : (n + 1) ^ 4 ≤ 3 * n ^ 4 := by nlinarith
    calc (n + 1) ^ 4 ≤ 3 * n ^ 4 := h5
      _ < 3 * 3 ^ n := by omega
      _ = 3 ^ (n + 1) := by ring
