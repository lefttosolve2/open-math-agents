import OMAStatements.S_mse_956466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_956466.main := by
  intro a h0 h1 h2 hr
  have key : ∀ n, a n ≤ 2 ^ n ∧ a (n + 1) ≤ 2 ^ (n + 1) ∧ a (n + 2) ≤ 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1, h2]
    | succ k ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨i2, i3, ?_⟩
      show a (k + 3) ≤ 2 ^ (k + 3)
      rw [hr k]
      have e1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
      have e3 : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by ring
      rw [e1] at i2
      rw [e2] at i3
      rw [e3]
      linarith
  exact fun n => (key n).1
