import OMAStatements.S_mse_1051587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1051587.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
    push_cast
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
