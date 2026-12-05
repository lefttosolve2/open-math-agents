import OMAStatements.S_mse_219693
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_219693.main := by
  intro n k
  induction n with
  | zero =>
    rw [Finset.prod_range_succ']
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have e1 : ∏ i ∈ Finset.range (k + 1), (n + i) = n * ∏ i ∈ Finset.range k, (n + 1 + i) := by
      rw [Finset.prod_range_succ', add_zero, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring
    have e2 : ∏ i ∈ Finset.range (k + 1), (n + 1 + i) = (∏ i ∈ Finset.range k, (n + 1 + i)) * (n + 1 + k) := Finset.prod_range_succ _ _
    rw [e1, e2]
    ring
