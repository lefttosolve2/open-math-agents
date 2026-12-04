import OMAStatements.S_mse_4377955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4377955.main := by
  intro n
  have h : 13 ^ n ≡ 4 ^ n [MOD 9] := Nat.ModEq.pow n (by decide)
  have e : (2 : ℕ) ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  rw [e, Nat.dvd_iff_mod_eq_zero]
  have h2 : (13 ^ n * 14 + 13 * 4 ^ n) % 9 = (4 ^ n * 14 + 13 * 4 ^ n) % 9 :=
    Nat.ModEq.add_right _ (Nat.ModEq.mul_right 14 h)
  rw [h2, show 4 ^ n * 14 + 13 * 4 ^ n = 9 * (3 * 4 ^ n) by ring]
  simp
