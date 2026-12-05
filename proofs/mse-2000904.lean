import OMAStatements.S_mse_2000904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2000904.main := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (i : ℚ) / 2 ^ i = 2 - ((m : ℚ) + 1 + 1) / 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      first
      | (field_simp; ring)
      | field_simp
      | ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h m, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
