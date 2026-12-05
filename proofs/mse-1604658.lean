import OMAStatements.S_mse_1604658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1604658.main := by
  intro n
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (Nat.factorial (2 ^ n)) = 2 ^ n - 1 := by
    have h := sub_one_mul_padicValNat_factorial (p := 2) (2 ^ n)
    have hd : (Nat.digits 2 (2 ^ n)).sum = 1 := by
      have := Nat.digits_base_pow_mul (b := 2) (k := n) (m := 1) (by norm_num) (by norm_num)
      rw [mul_one] at this
      rw [this, List.sum_append, Nat.digits_def' (by norm_num : 1 < 2) (by norm_num : 0 < 1)]
      simp
    rw [hd] at h
    simpa using h
  have hne : Nat.factorial (2 ^ n) ≠ 0 := Nat.factorial_ne_zero _
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · rw [padicValNat_dvd_iff_le hne, hv]
  · rw [padicValNat_dvd_iff_le hne, hv]
    omega
