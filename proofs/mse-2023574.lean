import OMAStatements.S_mse_2023574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2023574.main := by
  intro a h1 hr n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h1]
    norm_num
  | succ n hn ih =>
    have h := hr n hn
    rw [ih] at h
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
    have key : a (n + 1) * ((n : ℝ) + 1) = 1 := by
      calc a (n + 1) * ((n : ℝ) + 1) = (a (n + 1) * (1 / n + 1)) * n := by field_simp; ring
        _ = 1 / n * n := by rw [h]
        _ = 1 := by field_simp
    push_cast
    rw [eq_div_iff (by positivity)]
    exact key
