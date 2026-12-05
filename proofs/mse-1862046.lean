import OMAStatements.S_mse_1862046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1862046.main := by
  intro m n hm _ h
  have hcong : 2 ^ n + 1 ≡ 2 ^ (n % m) + 1 [MOD 2 ^ m - 1] := by
    have h1 : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by norm_num))
    have h2 : 2 ^ n = (2 ^ m) ^ (n / m) * 2 ^ (n % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [h2]
    have h3 := (h1.pow (n / m)).mul_right (2 ^ (n % m))
    rw [one_pow, one_mul] at h3
    exact h3.add_right 1
  have hd : 2 ^ m - 1 ∣ 2 ^ (n % m) + 1 :=
    (Nat.modEq_zero_iff_dvd).mp (hcong.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h))
  have hle := Nat.le_of_dvd (by positivity) hd
  have h4 : 2 ^ (n % m) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by have := Nat.mod_lt n (show m > 0 by omega); omega)
  have h5 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h6 : 4 ≤ 2 ^ (m - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
