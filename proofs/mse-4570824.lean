import OMAStatements.S_mse_4570824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4570824.main := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have e : ((m : ℚ) + 2) ^ 2 - ((m : ℚ) + 2) = ((m : ℚ) + 1) * ((m : ℚ) + 2) := by ring
    rw [e]
    push_cast
    field_simp
    ring
