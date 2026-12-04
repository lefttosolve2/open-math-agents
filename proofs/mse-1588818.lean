import OMAStatements.S_mse_1588818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1588818.main := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    have e : (-1 : ℚ) ^ m = -(-1) ^ (m - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp [pow_succ]
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, e]
    push_cast
    ring
