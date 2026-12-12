import OMAStatements.S_mse_4599572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4599572.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have h1 : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
    push_cast
    field_simp
    ring
