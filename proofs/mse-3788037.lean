import OMAStatements.S_mse_3788037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3788037.main := by
  rintro ⟨r, hr⟩
  have h1 : ((2 : ℝ) ^ (r : ℝ)) ^ (r.den : ℝ) = (3 : ℝ) ^ (r.den : ℝ) := by rw [hr]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have e : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [e, Real.rpow_intCast, Real.rpow_natCast] at h1
  rcases le_or_gt 0 r.num with hn | hn
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hm, zpow_natCast] at h1
    have h2 : (2 : ℕ) ^ m = 3 ^ r.den := by exact_mod_cast h1
    cases m with
    | zero =>
      have := Nat.one_lt_pow r.den_nz (by norm_num : 1 < 3)
      rw [pow_zero] at h2
      omega
    | succ m =>
      have h3 : 2 ∣ 3 ^ r.den := by
        rw [← h2]
        exact dvd_pow_self 2 (Nat.succ_ne_zero m)
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3
      omega
  · have h3 : (2 : ℝ) ^ r.num < 1 := zpow_lt_one_of_neg₀ (by norm_num) hn
    have h4 : (1 : ℝ) ≤ 3 ^ r.den := one_le_pow₀ (by norm_num)
    linarith
