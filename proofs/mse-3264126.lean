import OMAStatements.S_mse_3264126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3264126.main := by
  intro n
  have hs := Nat.sum_range_choose n
  have hr : ∑ k ∈ Finset.range (n + 1), (2 * (n - k) + 1) * n.choose k = ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * n.choose k := by
    rw [← Finset.sum_range_reflect (fun k => (2 * k + 1) * n.choose k) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega : k ≤ n)]
  have hsum : ∑ k ∈ Finset.range (n + 1), ((2 * k + 1) * n.choose k + (2 * (n - k) + 1) * n.choose k)
      = ∑ k ∈ Finset.range (n + 1), (2 * n + 2) * n.choose k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [← add_mul]
    congr 1
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hr] at hsum
  linarith
