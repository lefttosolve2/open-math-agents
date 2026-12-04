import OMAStatements.S_mse_1580114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1580114.main := by
  intro n x
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hb : BddAbove (Set.range fun j => |x j|) := (Set.finite_range _).bddAbove
  have h := le_ciSup hb i
  have h0 : 0 ≤ |x i| := abs_nonneg _
  calc x i ^ 2 = |x i| * |x i| := by rw [abs_mul_abs_self]; ring
    _ ≤ |x i| * ⨆ j, |x j| := mul_le_mul_of_nonneg_left h h0
