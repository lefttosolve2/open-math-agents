import OMAStatements.S_mo_347610

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  rw [mul_sum, show 3 = (1 : ℕ) + 2 by decide, add_pow]
  simp only [one_pow, one_mul]
  have h : n / 3 ≤ n := Nat.div_le_self _ _
  calc
    _ ≤ ∑ k ∈ range (n / 3 + 1), 2 ^ (n - k) * n.choose k := by
      apply sum_le_sum
      intro k hk
      have hk' : k ≤ n / 3 := by have := mem_range.mp hk; omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hk' _))
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))
