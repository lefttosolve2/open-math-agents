import OMAStatements.S_mo_347610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have h3 : 3 ^ n = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * 2 ^ (n - k) := by
    have := add_pow 1 2 n
    rw [show (1 : ℕ) + 2 = 3 by norm_num] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, one_mul, mul_comm, Nat.cast_id]
  rw [h3, Finset.mul_sum]
  calc ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * n.choose k
      ≤ ∑ k ∈ Finset.range (n / 3 + 1), n.choose k * 2 ^ (n - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n / 3 + 1 ≤ n + 1 by omega))
          (fun _ _ _ => Nat.zero_le _)

