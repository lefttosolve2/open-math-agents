import OMAStatements.S_mse_1323907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1323907.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨15 * (N + 1), ?_, by omega⟩
  show 31 ∣ ∑ i ∈ Finset.range (15 * (N + 1)), 10 ^ i
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h10 : (10 : ZMod 31) ^ (15 * (N + 1)) = 1 := by rw [pow_mul, show (10 : ZMod 31) ^ 15 = 1 by decide +kernel, one_pow]
  have hg : (∑ i ∈ Finset.range (15 * (N + 1)), (10 : ZMod 31) ^ i) * (10 - 1) = 0 := by rw [geom_sum_mul, h10, sub_self]
  have h9 : (10 : ZMod 31) - 1 = 9 := by norm_num
  rw [h9] at hg
  have h97 : (9 : ZMod 31) * 7 = 1 := by decide +kernel
  calc (∑ i ∈ Finset.range (15 * (N + 1)), (10 : ZMod 31) ^ i) = (∑ i ∈ Finset.range (15 * (N + 1)), (10 : ZMod 31) ^ i) * (9 * 7) := by rw [h97, mul_one]
    _ = ((∑ i ∈ Finset.range (15 * (N + 1)), (10 : ZMod 31) ^ i) * 9) * 7 := by rw [mul_assoc]
    _ = 0 := by rw [hg, zero_mul]
