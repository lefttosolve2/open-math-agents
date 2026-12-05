import OMAStatements.S_mse_3774065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3774065.main := by
  have T : ∀ m : ℕ, ∑ b ∈ Finset.range m, b * (m - b) = (m + 1).choose 3 := by
    intro m
    induction m with
    | zero => simp <;> rfl
    | succ k ih =>
      have hc : ∀ b ∈ Finset.range k, b * (k + 1 - b) = b * (k - b) + b := by
        intro b hb
        rw [Finset.mem_range] at hb
        rw [show k + 1 - b = (k - b) + 1 by omega]
        ring
      rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, mul_one, Finset.sum_congr rfl hc, Finset.sum_add_distrib, ih, Finset.sum_range_id, ← Nat.choose_two_right, show (k + 1 + 1).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 from Nat.choose_succ_succ' (k + 1) 2, show (k + 1).choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      ring
  intro n
  induction n with
  | zero => simp <;> rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 + 1 - k = 2 by omega, Nat.choose_self, mul_one]
    have hc : ∀ b ∈ Finset.range k, b * (k + 1 + 1 - b).choose 2 = b * (k + 1 - b).choose 2 + b * (k + 1 - b) := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [show k + 1 + 1 - b = (k + 1 - b) + 1 by omega, show (k + 1 - b + 1).choose 2 = (k + 1 - b).choose 1 + (k + 1 - b).choose 2 from Nat.choose_succ_succ' (k + 1 - b) 1, Nat.choose_one_right]
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ih]
    have hT := T (k + 1)
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, mul_one, show k + 1 + 1 = k + 2 from rfl] at hT
    rw [add_assoc, hT, show (k + 1 + 2).choose 4 = (k + 2).choose 3 + (k + 2).choose 4 from Nat.choose_succ_succ' (k + 2) 3]
    ring
