import OMAStatements.S_mse_501695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_501695.main := by
  intro n hn
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    interval_cases n <;> norm_num at h
  · intro h4
    clear hn
    induction n, h4 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have key : 7 * (k + 1) ^ 3 ≤ 5 * (7 * k ^ 3) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
        nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2), Nat.zero_le j]
      calc 7 * (k + 1) ^ 3 ≤ 5 * (7 * k ^ 3) := key
        _ < 5 * 5 ^ k := by linarith
        _ = 5 ^ (k + 1) := by ring
