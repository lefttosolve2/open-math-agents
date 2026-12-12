import OMAStatements.S_mse_1435835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1435835.main := by
  intro n h3 h4
  rcases (show n ≤ 5 ∨ 5 ≤ n by omega) with h | h
  · interval_cases n <;> first | omega | norm_num
  · clear h3 h4
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have key : (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
        nlinarith [Nat.zero_le (j ^ 4), Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2), Nat.zero_le j]
      calc (k + 1) ^ 4 ≤ 3 * k ^ 4 := key
        _ < 3 * 3 ^ (k + 1) := by linarith
        _ = 3 ^ (k + 1 + 1) := by ring
