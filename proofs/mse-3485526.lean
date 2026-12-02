import OMAStatements.S_mse_3485526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3485526.main := by
  intro s h0 hs n
  induction n with
  | zero =>
    rw [h0, Real.sqrt_lt' (by norm_num)]
    norm_num
  | succ n ih =>
    rw [hs n, Real.sqrt_lt' (by norm_num)]
    have h1 : Real.sqrt (s n) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [ih]
    nlinarith [h1]
