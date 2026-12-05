import OMAStatements.S_mse_1096235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1096235.main := by
  intro x h0 h3 hrec n hn
  have key : ∀ n : ℕ, 1 ≤ n → 0 < x n ∧ x n < 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨h0, h3⟩
    | succ m hm ih =>
      obtain ⟨ha, hb⟩ := ih
      rw [hrec m hm]
      have hd : 0 < 13 + x m := by linarith
      constructor
      · apply div_pos <;> linarith
      · rw [div_lt_iff₀ hd]; linarith
  exact (key n hn).2
