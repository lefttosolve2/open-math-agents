import OMAStatements.S_mse_534448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_534448.main := by
  rintro a b ⟨s, hs⟩ ⟨p, hp⟩
  constructor
  · have key : ∀ n : ℕ, (∃ m : ℤ, a ^ n + b ^ n = m) ∧ (∃ m : ℤ, a ^ (n + 1) + b ^ (n + 1) = m) := by
      intro n
      induction n with
      | zero => exact ⟨⟨2, by norm_num⟩, ⟨s, by rw [zero_add, pow_one, pow_one]; exact hs⟩⟩
      | succ n ih =>
        obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := ih
        refine ⟨⟨m2, h2⟩, ⟨s * m2 - p * m1, ?_⟩⟩
        push_cast
        rw [← hs, ← hp, ← h1, ← h2]
        ring
    exact fun n => (key n).1
  · intro hab n _
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have key : ∀ n : ℕ, (∃ m : ℤ, (a ^ n - b ^ n) / (a - b) = m) ∧ (∃ m : ℤ, (a ^ (n + 1) - b ^ (n + 1)) / (a - b) = m) := by
      intro n
      induction n with
      | zero => exact ⟨⟨0, by simp⟩, ⟨1, by rw [zero_add, pow_one, pow_one, div_self hne]; simp⟩⟩
      | succ n ih =>
        obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := ih
        refine ⟨⟨m2, h2⟩, ⟨s * m2 - p * m1, ?_⟩⟩
        push_cast
        rw [← hs, ← hp, ← h1, ← h2]
        field_simp
        ring
    exact (key n).1
