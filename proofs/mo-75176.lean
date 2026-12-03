import OMAStatements.S_mo_75176
import Mathlib
open OMA.S_mo_75176 in
theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  unfold hyper3F2
  set s := Finset.range (min m n + 1)
  have h1 : ∀ k ∈ s, m.choose k * n.choose k * (2 * k).choose k ≤
      (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by
    intro k _
    have : (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
    calc m.choose k * n.choose k * (2 * k).choose k ≤ m.choose k * n.choose k * 2 ^ (2 * k) :=
          Nat.mul_le_mul_left _ this
      _ = (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by ring
  have hA : ∑ k ∈ s, m.choose k * 2 ^ k ≤ 3 ^ m := by
    have e : (3 : ℕ) ^ m = ∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_pow]
      apply Finset.sum_congr rfl; intro k _; simp only [Nat.cast_id, one_pow, mul_one]; ring
    rw [e]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    simp only [s, Finset.mem_range] at hk ⊢
    omega
  have hB : ∀ k ∈ s, n.choose k * 2 ^ k ≤ 3 ^ n := by
    intro k hk
    have e : (3 : ℕ) ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_pow]
      apply Finset.sum_congr rfl; intro k _; simp only [Nat.cast_id, one_pow, mul_one]; ring
    rw [e]
    apply Finset.single_le_sum (f := fun k => n.choose k * 2 ^ k) (fun _ _ => Nat.zero_le _)
    simp only [s, Finset.mem_range] at hk ⊢
    omega
  calc ∑ k ∈ s, m.choose k * n.choose k * (2 * k).choose k
      ≤ ∑ k ∈ s, (m.choose k * 2 ^ k) * 3 ^ n := by
        apply Finset.sum_le_sum
        intro k hk
        exact (h1 k hk).trans (Nat.mul_le_mul_left _ (hB k hk))
    _ = (∑ k ∈ s, m.choose k * 2 ^ k) * 3 ^ n := by rw [Finset.sum_mul]
    _ ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_right _ hA
    _ = 3 ^ (m + n) := by rw [pow_add]
