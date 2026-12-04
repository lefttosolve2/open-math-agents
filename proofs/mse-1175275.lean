import OMAStatements.S_mse_1175275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1175275.main := by
  rintro ⟨q, hq⟩
  have hpos : 0 < Real.logb 5 2 := Real.logb_pos (by norm_num) (by norm_num)
  have key : (5 : ℝ) ^ (q : ℝ) = 2 := by
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hnum : 0 < q.num := by
    have h0 : (0 : ℝ) < q := by rw [hq]; exact hpos
    exact Rat.num_pos.mpr (by exact_mod_cast h0)
  have hden : ((q.num : ℤ) : ℝ) = (q : ℝ) * (q.den : ℝ) := by
    exact_mod_cast (Rat.mul_den_eq_num q).symm
  have h2 : (5 : ℝ) ^ ((q.num : ℤ) : ℝ) = (2 : ℝ) ^ ((q.den : ℕ) : ℝ) := by
    rw [hden, Real.rpow_mul (by norm_num), key]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hnum.le
  rw [hN, Int.cast_natCast, Real.rpow_natCast, Real.rpow_natCast] at h2
  have h3 : (5 : ℕ) ^ N = 2 ^ q.den := by exact_mod_cast h2
  have h4 : 2 ∣ 5 ^ N := by
    rw [h3]
    exact dvd_pow_self 2 q.den_nz
  have h5 : 2 ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
  omega
