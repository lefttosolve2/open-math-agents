import OMAStatements.S_mse_3503312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3503312.main := by
  intro f h0 h1 h2 x
  induction x with
  | zero =>
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [h1]
    · rw [h0 0 y hy, Nat.choose_eq_zero_of_lt hy]
      simp
  | succ n ih =>
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [h1]
      simp
    · rcases Nat.lt_or_ge (n + 1) y with hl | hl
      · rw [h0 _ _ hl, Nat.choose_eq_zero_of_lt hl]
        simp
      · obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
        rw [h2 (n + 1) (k + 1) hl hy]
        simp only [Nat.add_sub_cancel]
        rw [ih k, ih (k + 1), Nat.choose_succ_succ, pow_succ]
        ring
