import OMAStatements.S_mse_960661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_960661.main := by
  intro a h1 hr
  have step : ∀ k : ℕ, a (4 * k + 1) = 1389 → a (4 * k + 1) = 1389 ∧ a (4 * k + 2) = 694 / 695 ∧
      a (4 * k + 3) = -1 / 1389 ∧ a (4 * k + 4) = -695 / 694 := by
    intro k h
    have e2 : a (4 * k + 2) = 694 / 695 := by
      rw [show 4 * k + 2 = 4 * k + 1 + 1 by ring, hr (4 * k + 1) (by omega), h]; norm_num
    have e3 : a (4 * k + 3) = -1 / 1389 := by
      rw [show 4 * k + 3 = 4 * k + 2 + 1 by ring, hr (4 * k + 2) (by omega), e2]; norm_num
    have e4 : a (4 * k + 4) = -695 / 694 := by
      rw [show 4 * k + 4 = 4 * k + 3 + 1 by ring, hr (4 * k + 3) (by omega), e3]; norm_num
    exact ⟨h, e2, e3, e4⟩
  have key : ∀ k : ℕ, a (4 * k + 1) = 1389 ∧ a (4 * k + 2) = 694 / 695 ∧
      a (4 * k + 3) = -1 / 1389 ∧ a (4 * k + 4) = -695 / 694 := by
    intro k
    induction k with
    | zero => exact step 0 (by simpa using h1)
    | succ m ih =>
      apply step
      rw [show 4 * (m + 1) + 1 = 4 * m + 4 + 1 by ring, hr (4 * m + 4) (by omega), ih.2.2.2]
      norm_num
  exact ⟨(key 499).2.2.2, (key 500).1⟩
