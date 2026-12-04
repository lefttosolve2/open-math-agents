import OMAStatements.S_mo_75176
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Nat.choose N k * 2 ^ k = 3 ^ N := by
    intro N
    have h := add_pow (2 : ℕ) 1 N
    simp only [one_pow, mul_one, Nat.cast_id] at h
    calc ∑ k ∈ Finset.range (N + 1), Nat.choose N k * 2 ^ k
        = ∑ k ∈ Finset.range (N + 1), 2 ^ k * Nat.choose N k :=
          Finset.sum_congr rfl (fun k _ => Nat.mul_comm _ _)
      _ = (2 + 1) ^ N := h.symm
      _ = 3 ^ N := by norm_num
  have hb : ∀ k ∈ Finset.range (min m n + 1), Nat.choose n k * 2 ^ k ≤ 3 ^ n := by
    intro k hk
    rw [← hsum n]
    have hk' : k ∈ Finset.range (n + 1) := by
      simp only [Finset.mem_range] at hk ⊢
      have := min_le_right m n
      omega
    exact Finset.single_le_sum (f := fun j => Nat.choose n j * 2 ^ j) (fun _ _ => Nat.zero_le _) hk'
  unfold OMA.S_mo_75176.hyper3F2
  calc ∑ k ∈ Finset.range (min m n + 1), Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k
      ≤ ∑ k ∈ Finset.range (min m n + 1), (Nat.choose m k * 2 ^ k) * 3 ^ n := by
        apply Finset.sum_le_sum
        intro k hk
        have h4 : Nat.choose (2 * k) k ≤ 2 ^ k * 2 ^ k := by
          calc Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
            _ = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
        calc Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k
            ≤ Nat.choose m k * Nat.choose n k * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left _ h4
          _ = (Nat.choose m k * 2 ^ k) * (Nat.choose n k * 2 ^ k) := by ring
          _ ≤ (Nat.choose m k * 2 ^ k) * 3 ^ n := Nat.mul_le_mul_left _ (hb k hk)
    _ = (∑ k ∈ Finset.range (min m n + 1), Nat.choose m k * 2 ^ k) * 3 ^ n := by
        rw [Finset.sum_mul]
    _ ≤ (∑ k ∈ Finset.range (m + 1), Nat.choose m k * 2 ^ k) * 3 ^ n := by
        apply Nat.mul_le_mul_right
        apply Finset.sum_le_sum_of_subset
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        have := min_le_left m n
        omega
    _ = 3 ^ m * 3 ^ n := by rw [hsum m]
    _ = 3 ^ (m + n) := by rw [pow_add]
