import OMAStatements.S_mse_507142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_507142.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have e : (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * 2 ^ (n + 1 - k)) = 2 * ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * 2 ^ (n - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      ring
    rw [e, ih]
    push_cast
    ring
