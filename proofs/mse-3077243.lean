import OMAStatements.S_mse_3077243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3077243.main := by
  intro n
  have e : 2 ^ (3 * n) * 3 ^ n = 24 ^ n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [e]
  clear e
  induction n with
  | zero => simp
  | succ k ih =>
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (4 * k) 4
    rw [show 4 * k + 4 = 4 * (k + 1) by ring] at h
    rw [pow_succ]
    exact (mul_dvd_mul ih (by decide : 24 ∣ Nat.factorial 4)).trans h
