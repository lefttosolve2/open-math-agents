import OMAStatements.S_mse_428649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_428649.main := by
  refine ⟨by norm_num, fun N => ?_⟩
  have step : ∀ n : ℕ, ∃ k m : ℤ, (n : ℤ) < k ∧ 1 ≤ k ∧ 0 < m ∧ (4 * k - 1) ^ 2 + (4 * k) ^ 2 = m ^ 2 := by
    intro n
    induction n with
    | zero => exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    | succ n ih =>
      obtain ⟨k, m, h1, h2, h3, h4⟩ := ih
      refine ⟨17 * k + 3 * m - 2, 96 * k + 17 * m - 12, ?_, ?_, ?_, ?_⟩
      · push_cast
        linarith
      · linarith
      · linarith
      · linear_combination h4
  obtain ⟨k, m, h1, -, -, h4⟩ := step N.toNat
  exact ⟨k, m, by omega, h4⟩
