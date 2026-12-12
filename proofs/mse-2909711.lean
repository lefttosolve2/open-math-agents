import OMAStatements.S_mse_2909711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2909711.main := by
  intro u h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ m hm ih =>
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hrec m hm, ih, mul_div_cancel_left₀ _ hm0]
    push_cast
    ring
