import OMAStatements.S_mse_287563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_287563.main := by
  intro a h1 h2 hrec
  have key : ∀ n, 1 ≤ n → a n ≤ 2 ∧ a (n + 1) ≤ 2 - 9 / 3 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [h1, h2]
    | succ k hk ih =>
      have hpos : (0 : ℝ) < 9 / 3 ^ (k + 1) := by positivity
      refine ⟨by linarith [ih.2], ?_⟩
      rw [hrec k hk]
      have hp : (0 : ℝ) < 3 ^ k := by positivity
      have e1 : (9 : ℝ) / 3 ^ (k + 1) = 3 * (1 / 3 ^ k) := by
        rw [pow_succ]
        first
        | (field_simp; ring)
        | field_simp
        | ring
      have e2 : (9 : ℝ) / 3 ^ (k + 1 + 1) = 1 / 3 ^ k := by
        rw [pow_succ, pow_succ]
        first
        | (field_simp; ring)
        | field_simp
        | ring
      have e3 : a k / 3 ^ k ≤ 2 * (1 / 3 ^ k) := by
        rw [show 2 * (1 / (3 : ℝ) ^ k) = 2 / 3 ^ k by ring]
        exact div_le_div_of_nonneg_right ih.1 hp.le
      linarith [ih.2]
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [h1]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := (key m (by omega)).2
    have hp : (0 : ℝ) < 9 / 3 ^ (m + 1) := by positivity
    linarith
