import OMAStatements.S_mse_3797733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3797733.main := by
  intro a h1 hrec
  have key : ∀ n : ℕ, 1 ≤ n → (5 : ℝ) ^ (a n) = 3 * n + 2 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        norm_num [h1]
      · have ih' := ih h
        have hr := hrec m h
        have e : a (m + 1) = a m + (a (m + 1) - a m) := by ring
        have hm : (m : ℝ) + 2 / 3 ≠ 0 := by positivity
        rw [e, Real.rpow_add (by norm_num), ih', hr]
        push_cast
        field_simp
        ring
  have h207 : (5 : ℝ) ^ (a 207) = 623 := by
    rw [key 207 (by norm_num)]
    norm_num
  have l3 : (5 : ℝ) ^ (3 : ℝ) = 125 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have l4 : (5 : ℝ) ^ (4 : ℝ) = 625 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have lo : (3 : ℝ) ≤ a 207 :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 5)).mp (by rw [l3, h207]; norm_num)
  have hi : a 207 < 4 :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 5)).mp (by rw [l4, h207]; norm_num)
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
