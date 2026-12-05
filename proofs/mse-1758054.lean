import OMAStatements.S_mse_1758054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1758054.main := by
  intro a h0 h n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    have hp : 0 < (n : ℝ) ^ 2 - n + 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
    have hD : (n : ℝ) ^ 2 - n + 2 ≠ 0 := hp.ne'
    have ht : 0 < 2 / ((n : ℝ) ^ 2 - n + 2) := div_pos two_pos hp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [h, ih]
    push_cast
    rw [show ((n:ℝ) + 1) ^ 2 - ((n:ℝ) + 1) + 2 = ((n:ℝ) ^ 2 - n + 2) + 2 * n by ring]
    generalize ((n:ℝ) ^ 2 - n + 2) = D at hp ⊢
    have hD2 : D ≠ 0 := hp.ne'
    have hE : D + 2 * n ≠ 0 := (by linarith : (0:ℝ) < D + 2 * n).ne'
    have e1 : 1 + (n:ℝ) * (2 / D) = (D + 2 * n) / D := by first | (field_simp; ring) | field_simp
    first | rw [e1, div_div_div_cancel_right₀ hD2] | (rw [e1]; field_simp)
