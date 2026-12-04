import OMAStatements.S_mse_2569506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2569506.main := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 + n = n * n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have e : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
      rw [e, Nat.choose_one_right]
      nlinarith [ih]
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have e1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have e2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have e3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    rw [e1, e2, e3, Nat.choose_zero_right, Nat.choose_one_right]
    rw [Nat.choose_one_right] at ih
    have := h2 k
    nlinarith [ih, this]
