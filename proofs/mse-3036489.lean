import OMAStatements.S_mse_3036489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3036489.main := by
  intro k l
  have inner : ∀ i m : ℕ, (∑ j ∈ Finset.range (m + 1), (i + j).choose i) = (i + m + 1).choose (i + 1) := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show i + (m + 1) = i + m + 1 by omega, Nat.choose_succ_succ' (i + m + 1) i]
      ring
  have outer : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), (i + l + 1).choose (i + 1)) + 1 = (k + l + 2).choose (k + 1) := by
    intro k
    induction k with
    | zero => simp only [Finset.sum_range_one, zero_add, Nat.choose_one_right] <;> omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih, show k + 1 + l + 1 = k + l + 2 by omega, show k + 1 + l + 2 = k + l + 2 + 1 by omega, Nat.choose_succ_succ' (k + l + 2) (k + 1)]
  rw [Finset.sum_congr rfl (fun i _ => inner i l)]
  have := outer k
  omega
