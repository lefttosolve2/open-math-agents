import OMAStatements.S_mo_347610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have h3 : (3 : ℕ) ^ n = ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * Nat.choose n k := by
    have h := add_pow (1 : ℕ) 2 n
    simpa using h
  rw [h3, Finset.mul_sum]
  have hsub : Finset.range (n / 3 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  calc ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * Nat.choose n k
      ≤ ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - k) * Nat.choose n k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n / 3 + 1 := Finset.mem_range.1 hk
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * Nat.choose n k :=
        Finset.sum_le_sum_of_subset hsub
