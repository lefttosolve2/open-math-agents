import OMAStatements.S_mse_3641720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3641720.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e : ∑ i ∈ Finset.Icc 1 k, 2 ^ (i - 1) * 3 ^ (k + 1 - i) = 3 * ∑ i ∈ Finset.Icc 1 k, 2 ^ (i - 1) * 3 ^ (k - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      ring
    rw [e, ih]
    simp only [Nat.sub_self, Nat.add_sub_cancel, pow_zero, mul_one]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ 3 k, pow_succ 2 k]
    omega
