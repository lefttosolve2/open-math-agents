import OMAStatements.S_mse_359732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_359732.main := by
  intro n hp h3 h
  have hr : n % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have e : 2 ^ n = 8 ^ (n / 3) * 2 ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul]
    norm_num
  have h8 : 8 ^ (n / 3) % 7 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr' | hr'
  · rw [hr', pow_one] at e
    omega
  · rw [hr'] at e
    norm_num at e
    omega
