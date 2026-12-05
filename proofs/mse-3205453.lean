import OMAStatements.S_mse_3205453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3205453.main := by
  rintro ⟨q, hq⟩
  have hpos : 0 < Real.logb 5 7 := Real.logb_pos (by norm_num) (by norm_num)
  have hnum : 0 < q.num := by
    have h : (0 : ℝ) < q := by rw [hq]; exact hpos
    exact Rat.num_pos.mpr (by exact_mod_cast h)
  have h7 : (5 : ℝ) ^ (q : ℝ) = 7 := by
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hqd : (q : ℝ) * q.den = q.num := by
    have := Rat.mul_den_eq_num q
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have e1 : (5 : ℝ) ^ ((q : ℝ) * q.den) = 7 ^ q.den := by
    rw [Real.rpow_mul (by norm_num), h7, Real.rpow_natCast]
  rw [hqd, hk, Int.cast_natCast, Real.rpow_natCast] at e1
  have key : (5 : ℕ) ^ k = 7 ^ q.den := by exact_mod_cast e1
  have hk0 : 0 < k := by omega
  have h5 : 5 ∣ 7 ^ q.den := by
    rw [← key]
    exact dvd_pow_self 5 hk0.ne'
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5
  norm_num at this
