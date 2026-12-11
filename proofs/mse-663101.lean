import OMAStatements.S_mse_663101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_663101.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    push_cast
    field_simp
    ring
